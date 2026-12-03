import OMAStatements.S_mo_323164
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

namespace D8Ant
open OMA.S_mo_323164
open scoped symmDiff


def strip (i : ℕ) (p : Cell) : Prop :=
  (p.2-3)/2 + 4*(i : ℤ) ≤ p.1 ∧ p.1 < (p.2-3)/2 + 4*(i : ℤ)+4
instance (i : ℕ) (p : Cell) : Decidable (strip i p) := inferInstanceAs (Decidable (_ ∧ _))

def seed : State Bool := ⟨blockAnt, ∅⟩
def localState (t : ℕ) : State Bool := run t seed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma seed_return_ants : (localState 44).ants = seed.ants := by
  funext b
  cases b <;> decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma seed_return_black : (localState 44).black = ∅ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma seed_certificate : ∀ t : Fin 44,
    (∀ b : Bool, strip 0 ((localState t.val).ants b).cell) ∧
    (∀ p ∈ (localState t.val).black, strip 0 p) ∧
    (t.val ≠ 0 → (localState t.val).black.Nonempty ∨
      ∀ b : Bool, ((localState t.val).ants b).heading ≠ 3) := by decide

lemma strip_translate (i : ℕ) (p : Cell) : strip i (OMA.S_mo_323164.translate i p) ↔ strip 0 p := by
  dsimp [strip, OMA.S_mo_323164.translate]
  omega

lemma strip_unique {i j : ℕ} {p : Cell} (hi : strip i p) (hj : strip j p) : i = j := by
  dsimp [strip] at hi hj
  omega

lemma translate_injective (i : ℕ) : Function.Injective (OMA.S_mo_323164.translate i) := by
  intro p q h
  apply Prod.ext
  · have := congrArg Prod.fst h
    dsimp [OMA.S_mo_323164.translate] at this
    omega
  · simpa only [OMA.S_mo_323164.translate] using congrArg (fun z : Cell => z.2) h

lemma advance_translate (i : ℕ) (b : Bool) (a : Ant) :
    advance b (translateAnt i a) = translateAnt i (advance b a) := by
  simp [advance, translateAnt, OMA.S_mo_323164.translate, add_assoc, add_comm, add_left_comm]


lemma state_ext {ι : Type} {s t : State ι}
    (ha : s.ants = t.ants) (hb : s.black = t.black) : s = t := by
  cases s
  cases t
  congr <;> assumption

lemma local_return : localState 44 = seed :=
  state_ext seed_return_ants seed_return_black

lemma local_mod (t : ℕ) : localState (t % 44) = localState t := by
  have h : Function.IsPeriodicPt (@step Bool _) 44 seed := local_return
  exact h.iterate_mod_apply t

lemma local_ants_strip (t : ℕ) (b : Bool) : strip 0 ((localState t).ants b).cell := by
  rw [← local_mod t]
  exact (seed_certificate ⟨t % 44, Nat.mod_lt _ (by decide)⟩).1 b

lemma local_black_strip (t : ℕ) : ∀ p ∈ (localState t).black, strip 0 p := by
  rw [← local_mod t]
  exact (seed_certificate ⟨t % 44, Nat.mod_lt _ (by decide)⟩).2.1

def assembly (n : ℕ) (r : State Bool) : State (Fin n × Bool) :=
  ⟨fun a => translateAnt a.1.val (r.ants a.2),
    Finset.univ.biUnion fun i : Fin n => r.black.image (OMA.S_mo_323164.translate i.val)⟩

lemma image_strip {S : Finset Cell} (hS : ∀ p ∈ S, strip 0 p)
    {i : ℕ} {p : Cell} (h : p ∈ S.image (OMA.S_mo_323164.translate i)) : strip i p := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
  exact (strip_translate i q).mpr (hS q hq)

lemma mem_assembly_black (n : ℕ) (r : State Bool)
    (hr : ∀ p ∈ r.black, strip 0 p) (i : Fin n) (p : Cell) (hp : strip 0 p) :
    OMA.S_mo_323164.translate i.val p ∈ (assembly n r).black ↔ p ∈ r.black := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
    have hij : i = j := Fin.ext (strip_unique ((strip_translate i.val p).mpr hp)
      (image_strip hr hj))
    subst j
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hj
    have : q = p := translate_injective i.val hqp
    simpa [this] using hq
  · intro h
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, h, rfl⟩⟩

lemma occupied_assembly (n : ℕ) (r : State Bool) :
    occupied (assembly n r) =
      Finset.univ.biUnion (fun i : Fin n => (occupied r).image (OMA.S_mo_323164.translate i.val)) := by
  ext p
  simp only [occupied, assembly, translateAnt, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_biUnion, Prod.exists]
  aesop

lemma xor_exists {ι : Type} (P Q : ι → Prop)
    (hu : ∀ i j, (P i ∨ Q i) → (P j ∨ Q j) → i = j) :
    ((∃ i, P i) ∧ ¬(∃ i, Q i) ∨ (∃ i, Q i) ∧ ¬(∃ i, P i)) ↔
      ∃ i, (P i ∧ ¬Q i ∨ Q i ∧ ¬P i) := by
  constructor
  · rintro (⟨⟨i, hi⟩, hq⟩ | ⟨⟨i, hi⟩, hp⟩)
    · exact ⟨i, Or.inl ⟨hi, fun h => hq ⟨i, h⟩⟩⟩
    · exact ⟨i, Or.inr ⟨hi, fun h => hp ⟨i, h⟩⟩⟩
  · rintro ⟨i, (⟨hi, hq⟩ | ⟨hi, hp⟩)⟩
    · refine Or.inl ⟨⟨i, hi⟩, ?_⟩
      rintro ⟨j, hj⟩
      have hij := hu i j (Or.inl hi) (Or.inr hj)
      exact hq (hij.symm ▸ hj)
    · refine Or.inr ⟨⟨i, hi⟩, ?_⟩
      rintro ⟨j, hj⟩
      have hij := hu i j (Or.inr hi) (Or.inl hj)
      exact hp (hij.symm ▸ hj)

lemma union_xor (n : ℕ) (S T : Finset Cell)
    (hS : ∀ p ∈ S, strip 0 p) (hT : ∀ p ∈ T, strip 0 p) :
    (Finset.univ.biUnion fun i : Fin n => S.image (OMA.S_mo_323164.translate i.val)) ∆
        (Finset.univ.biUnion fun i : Fin n => T.image (OMA.S_mo_323164.translate i.val)) =
      Finset.univ.biUnion (fun i : Fin n => (S ∆ T).image (OMA.S_mo_323164.translate i.val)) := by
  ext p
  simp only [Finset.mem_symmDiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [xor_exists]
  · apply exists_congr
    intro i
    rw [Finset.image_symmDiff S T (translate_injective i.val), Finset.mem_symmDiff]
  · intro i j hi hj
    apply Fin.ext
    apply strip_unique
    · rcases hi with hi | hi
      · exact image_strip hS hi
      · exact image_strip hT hi
    · rcases hj with hj | hj
      · exact image_strip hS hj
      · exact image_strip hT hj

lemma assembly_step (n : ℕ) (r : State Bool)
    (ha : ∀ b, strip 0 (r.ants b).cell) (hb : ∀ p ∈ r.black, strip 0 p) :
    step (assembly n r) = assembly n (step r) := by
  apply state_ext
  · funext a
    change advance (decide (OMA.S_mo_323164.translate a.1.val (r.ants a.2).cell ∈ (assembly n r).black))
        (translateAnt a.1.val (r.ants a.2)) =
      translateAnt a.1.val (advance (decide ((r.ants a.2).cell ∈ r.black)) (r.ants a.2))
    simpa only [mem_assembly_black n r hb a.1 _ (ha a.2)] using
      advance_translate a.1.val (decide ((r.ants a.2).cell ∈ r.black)) (r.ants a.2)
  · change (assembly n r).black ∆ occupied (assembly n r) = _
    rw [occupied_assembly]
    exact union_xor n r.black (occupied r) hb (by
      intro p hp
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
      exact ha b)

lemma assembly_initial (n : ℕ) : assembly n seed = initial n := by
  apply state_ext
  · rfl
  · ext p
    simp [assembly, seed, initial, Finset.mem_biUnion]

lemma local_succ (t : ℕ) : localState (t+1) = step (localState t) := by
  exact Function.iterate_succ_apply' step t seed

lemma global_assembly (n t : ℕ) : run t (initial n) = assembly n (localState t) := by
  induction t with
  | zero => exact (assembly_initial n).symm
  | succ t ih =>
    rw [show run (t+1) (initial n) = step (run t (initial n)) from
      Function.iterate_succ_apply' step t (initial n)]
    rw [ih, assembly_step n _ (local_ants_strip t) (local_black_strip t), ← local_succ]



lemma global_return (n : ℕ) : run 44 (initial n) = initial n := by
  rw [global_assembly, local_return, assembly_initial]

lemma no_early_return (n : ℕ) (hn : 0 < n) (t : ℕ) (ht : 0 < t) (ht44 : t < 44)
    (hr : sameConfiguration (run t (initial n)) (initial n)) : False := by
  let i0 : Fin n := ⟨0, hn⟩
  rcases (seed_certificate ⟨t, ht44⟩).2.2 (Nat.ne_of_gt ht) with hb | hh
  · obtain ⟨p, hp⟩ := hb
    have hmem : OMA.S_mo_323164.translate i0.val p ∈ (run t (initial n)).black := by
      rw [global_assembly]
      exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have he : (run t (initial n)).black = ∅ := hr.1
    rw [he] at hmem
    simpa using hmem
  · have hm : (run t (initial n)).ants (i0, false) ∈
        Finset.univ.image (initial n).ants := by
      rw [← hr.2]
      exact Finset.mem_image.mpr ⟨(i0, false), Finset.mem_univ _, rfl⟩
    obtain ⟨⟨j, b⟩, _, he⟩ := Finset.mem_image.mp hm
    have hhead := congrArg Ant.heading he
    have hinit : ((initial n).ants (j,b)).heading = 3 := by
      cases b <;> rfl
    have hglobal : ((run t (initial n)).ants (i0,false)).heading =
        ((localState t).ants false).heading := by
      rw [global_assembly]
      rfl
    apply hh false
    rw [← hglobal, ← hhead, hinit]

lemma least_period (n : ℕ) (hn : 0 < n) :
    IsLeast {t : ℕ | 0 < t ∧ sameConfiguration (run t (initial n)) (initial n)} 44 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [global_return]
    exact ⟨rfl, rfl⟩
  · intro t ht
    by_cases h : 44 ≤ t
    · exact h
    · exact False.elim (no_early_return n hn t ht.1 (by omega) ht.2)

lemma global_strip (n t : ℕ) (i : Fin n) (b : Bool) :
    strip i.val ((run t (initial n)).ants (i,b)).cell := by
  rw [global_assembly]
  exact (strip_translate i.val _).mpr (local_ants_strip t b)

lemma separate (n : ℕ) (i j : Fin n) (hij : i ≠ j) (a b : Bool) (t u : ℕ) :
    ((run t (initial n)).ants (i,a)).cell ≠ ((run u (initial n)).ants (j,b)).cell := by
  intro h
  have hi := global_strip n t i a
  have hj := global_strip n u j b
  rw [h] at hi
  exact hij (Fin.ext (strip_unique hi hj))

lemma whole : ∀ n : ℕ, 0 < n →
    IsLeast {t : ℕ | 0 < t ∧ sameConfiguration (run t (initial n)) (initial n)} 44 ∧
    ∀ (i j : Fin n), i ≠ j → ∀ (a b : Bool) (t u : ℕ),
      ((run t (initial n)).ants (i, a)).cell ≠
        ((run u (initial n)).ants (j, b)).cell := by
  intro n hn
  exact ⟨least_period n hn, separate n⟩


end D8Ant

theorem OMA.solution : type_of% @OMA.S_mo_323164.main := by
  exact D8Ant.whole
