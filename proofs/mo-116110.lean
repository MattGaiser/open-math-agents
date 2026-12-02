import OMAStatements.S_mo_116110

namespace D8WheelCapacity
open SimpleGraph OMA.S_mo_116110

lemma indep_le {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : ∀ x y, f x=f y ∨ H.Adj (f x) (f y) → x=y ∨ G.Adj x y) :
    G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨s,hs⟩ := exists_isNIndepSet_indepNum (G := G)
  have hinj : Set.InjOn f (s : Set V) := by
    intro x hx y hy he
    by_contra hxy
    rcases hf x y (Or.inl he) with h | h
    · exact hxy h
    · exact hs.isIndepSet hx hy hxy h
  have himage : H.IsIndepSet (s.image f) := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x,hx,rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y,hy,rfl⟩
    have hxy : x≠y := fun h => huv (congrArg f h)
    intro hadj
    rcases hf x y (Or.inr hadj) with h | h
    · exact hxy h
    · exact hs.isIndepSet hx hy hxy h
  calc
    G.indepNum = s.card := hs.card_eq.symm
    _ = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ H.indepNum := himage.card_le_indepNum

lemma power_indep_le {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : ∀ x y, f x=f y ∨ H.Adj (f x) (f y) → x=y ∨ G.Adj x y) (k : ℕ) :
    (strongPower G k).indepNum ≤ (strongPower H k).indepNum := by
  apply indep_le _ _ (fun x i => f (x i))
  intro x y h
  by_cases hxy : x=y
  · exact Or.inl hxy
  · right
    refine ⟨hxy,?_⟩
    intro i
    apply hf
    rcases h with he | ha
    · exact Or.inl (congrFun he i)
    · exact ha.2 i

def foldHub : Option (Fin 5) → Fin 5 := fun v => v.getD 3

instance decWheel (s : Finset (Fin 5)) : DecidableRel (wheel s).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [wheel] <;> infer_instance

lemma fold_empty : ∀ x y, foldHub x=foldHub y ∨ (cycleGraph 5).Adj (foldHub x) (foldHub y) →
    x=y ∨ (wheel ∅).Adj x y := by decide +kernel
lemma fold_one : ∀ x y, foldHub x=foldHub y ∨ (cycleGraph 5).Adj (foldHub x) (foldHub y) →
    x=y ∨ (wheel {0}).Adj x y := by decide +kernel
lemma fold_two : ∀ x y, foldHub x=foldHub y ∨ (cycleGraph 5).Adj (foldHub x) (foldHub y) →
    x=y ∨ (wheel {0,1}).Adj x y := by decide +kernel

lemma capacity_eq (s : Finset (Fin 5))
    (hf : ∀ x y, foldHub x=foldHub y ∨ (cycleGraph 5).Adj (foldHub x) (foldHub y) →
      x=y ∨ (wheel s).Adj x y) : shannonCapacity (wheel s)=shannonCapacity (cycleGraph 5) := by
  have hi : ∀ x y : Fin 5, some x=some y ∨ (wheel s).Adj (some x) (some y) →
      x=y ∨ (cycleGraph 5).Adj x y := by
    intro x y h
    rcases h with h | h
    · exact Or.inl (Option.some.inj h)
    · exact Or.inr h
  have he (k : ℕ) : (strongPower (wheel s) k).indepNum=(strongPower (cycleGraph 5) k).indepNum :=
    Nat.le_antisymm (power_indep_le _ _ foldHub hf k) (power_indep_le _ _ some hi k)
  simp only [shannonCapacity,he]

lemma whole : shannonCapacity (wheel ∅)=shannonCapacity (cycleGraph 5) ∧
    shannonCapacity (wheel {0})=shannonCapacity (cycleGraph 5) ∧
    shannonCapacity (wheel {0,1})=shannonCapacity (cycleGraph 5) :=
  ⟨capacity_eq _ fold_empty,capacity_eq _ fold_one,capacity_eq _ fold_two⟩

end D8WheelCapacity

theorem OMA.solution : type_of% @OMA.S_mo_116110.main := D8WheelCapacity.whole
