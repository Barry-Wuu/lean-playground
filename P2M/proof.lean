import Mathlib

set_option autoImplicit false

namespace PvsNPSolver

/-- Möbius 型二重和交换。
stored p monomial = ∑_{probe ⊆ monomial} f (p ∪ probe)（valid 条件），
LHS = ∑_{a ⊆ restored} stored (pin ∪ a) residual
    = ∑_{a ⊆ restored} ∑_{b ⊆ residual} f (pin ∪ a ∪ b)
    = ∑_{c ⊆ restored ∪ residual} f (pin ∪ c)   （disjoint 唯一分解双射）
    = RHS -/
theorem trimmed_cofactorCoeff {I A : Type} [DecidableEq I] [AddCommMonoid A]
    (f : Finset I → A) (stored : Finset I → Finset I → A)
    (pin restored residual : Finset I) (limit : ℕ)
    (apart : Disjoint restored residual)
    (fit : pin.card + (restored ∪ residual).card ≤ limit)
    (valid : ∀ p monomial, p.card + monomial.card ≤ limit →
      stored p monomial = (∑ probe ∈ monomial.powerset, f (p ∪ probe))) :
    (∑ probe ∈ restored.powerset, stored (pin ∪ probe) residual) =
      ∑ probe ∈ (restored ∪ residual).powerset, f (pin ∪ probe) := by
  -- 展开 LHS 里的 stored：双重和
  have expand : ∀ a ∈ restored.powerset,
      stored (pin ∪ a) residual = ∑ b ∈ residual.powerset, f ((pin ∪ a) ∪ b) := by
    intro a ha
    have ha' : a ⊆ restored := Finset.mem_powerset.mp ha
    have hcard : (pin ∪ a).card + residual.card ≤ limit := by
      have h1 : (pin ∪ a).card ≤ pin.card + a.card := Finset.card_union_le pin a
      have h2 : a.card ≤ restored.card := Finset.card_le_card ha'
      have h3 : residual.card ≤ (restored ∪ residual).card :=
        Finset.card_le_card (by simp)
      have h4 : pin.card + restored.card + residual.card
          ≤ pin.card + (restored ∪ residual).card := by
        have : restored.card + residual.card = (restored ∪ residual).card :=
          (Finset.card_union_of_disjoint apart).symm
        omega
      omega
    rw [valid (pin ∪ a) residual hcard]
  rw [Finset.sum_congr rfl (fun a ha => expand a ha)]
  -- LHS: ∑_{a⊆R} ∑_{b⊆S} f((pin∪a)∪b) = ∑_{a⊆R} ∑_{b⊆S} f(pin∪(a∪b))
  simp only [Finset.union_assoc]
  -- RHS: ∑_{c⊆R∪S} f(pin∪c) = ∑_{a⊆R} ∑_{b⊆S} f(pin∪(a∪b))
  have rhs_split : ∑ c ∈ (restored ∪ residual).powerset, f (pin ∪ c)
      = ∑ a ∈ restored.powerset, ∑ b ∈ residual.powerset, f (pin ∪ (a ∪ b)) := by
    rw [← Finset.sum_product' restored.powerset residual.powerset
      (fun a b => f (pin ∪ (a ∪ b)))]
    rw [Finset.sum_nbij' (fun ab => ab.1 ∪ ab.2)
        (fun c => (c ∩ restored, c ∩ residual))]
    · intro ab hab
      have h1 : ab.1 ⊆ restored := Finset.mem_powerset.mp (Finset.mem_product.mp hab).1
      have h2 : ab.2 ⊆ residual := Finset.mem_powerset.mp (Finset.mem_product.mp hab).2
      exact Finset.mem_powerset.mpr (Finset.union_subset_union h1 h2)
    · intro c hc
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro ab hab
      have h1 : ab.1 ⊆ restored := Finset.mem_powerset.mp (Finset.mem_product.mp hab).1
      have h2 : ab.2 ⊆ residual := Finset.mem_powerset.mp (Finset.mem_product.mp hab).2
      apply Prod.ext
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro h
          rcases h with ⟨hmem, hxR⟩
          rcases hmem with hx1 | hx2
          · exact hx1
          · exact False.elim ((Finset.disjoint_left.mp apart hxR) (h2 hx2))
        · intro hx1
          exact ⟨Or.inl hx1, h1 hx1⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro h
          rcases h with ⟨hmem, hxS⟩
          rcases hmem with hx1 | hx2
          · exact False.elim ((Finset.disjoint_right.mp apart hxS) (h1 hx1))
          · exact hx2
        · intro hx2
          exact ⟨Or.inr hx2, h2 hx2⟩
    · intro c hc
      have hc' : c ⊆ restored ∪ residual := Finset.mem_powerset.mp hc
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro h
        rcases h with h | h
        · exact h.1
        · exact h.1
      · intro hxC
        rcases Finset.mem_union.mp (hc' hxC) with hxR | hxS
        · exact Or.inl ⟨hxC, hxR⟩
        · exact Or.inr ⟨hxC, hxS⟩
    · intro ab hab
      rfl
  rw [rhs_split]

end PvsNPSolver
