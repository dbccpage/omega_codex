import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.FiniteGeneration
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace SmallSlopeIteration
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem iter {M : Type} [AddCommGroup M] [Module (∀ n, R n) M] (Ψ : M →ₗ[∀ n, R n] M) (g : ∀ n, R n) (y : M)
    (hy : y = g • Ψ y) : ∀ k : ℕ, y = g ^ k • (Ψ ^ k) y := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : (Ψ ^ k) y = (Ψ ^ k) (g • Ψ y) := congrArg _ hy
    rw [map_smul] at h2
    rw [pow_succ g k, pow_succ Ψ k, Module.End.mul_apply, mul_smul, ← h2]
    exact ih

theorem sm (T : ComplexTower₂ R) (t ϖ v v' : ∀ n, R n) (a h : ℕ) (ψ : T.Hom T) (hha : h < a) (hv : v * v' = 1)
    (hnil : T.Nil U ϖ) (hψ : ∀ i, ∃ hi : i ≤ ψ.σ i, ∀ᶠ n in (U : Filter ℕ), ∀ j x,
      t n • (T.tr n hi).f j x = ϖ n ^ a • (ψ.f n i).f j x)
    (j : ℕ) (x : (T.cone (t - ϖ ^ h * v)).L U j) : ϖ ^ h • x = 0 := by
  have hk : ∀ y : (T.cone (t - ϖ ^ h * v)).L U j, (t - ϖ ^ h * v) • y = 0 :=
    ConeAnnihilationLemmas.limit_smul_eq_zero_of_eventually _ j _ (fun i => Filter.Eventually.of_forall fun n y => ConeAnnihilationLemmas.cone_kill (T.X n i) _ j y)
  have hrel := ConeAnnihilationLemmas.psi_rel (U := U) T (t - ϖ ^ h * v) t (ϖ ^ a) ψ hψ j
  have key : ∀ y, ϖ ^ h • y = (ϖ ^ (a - h) * v') • (ψ.cone (t - ϖ ^ h * v)).lm U j (ϖ ^ h • y) := by
    intro y
    have h1 := hk y
    rw [sub_smul, sub_eq_zero] at h1
    rw [map_smul, smul_smul]
    calc ϖ ^ h • y = (v' * (ϖ ^ h * v)) • y := by
          rw [show v' * (ϖ ^ h * v) = ϖ ^ h by rw [mul_comm, mul_assoc, hv, mul_one]]
      _ = v' • (t • y) := by rw [mul_smul, h1]
      _ = v' • (ϖ ^ a • (ψ.cone (t - ϖ ^ h * v)).lm U j y) := by rw [hrel]
      _ = _ := by
          rw [smul_smul, show ϖ ^ (a - h) * v' * ϖ ^ h = v' * ϖ ^ a by
            rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hha.le, mul_comm]]
  apply Subtype.ext
  funext i
  obtain ⟨e, he⟩ := hnil i
  have hit := iter _ _ _ (key x) e
  have hd : (a - h) * e = e + (a - h - 1) * e := by
    obtain ⟨d, hd⟩ : ∃ d, a - h = d + 1 := ⟨a - h - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    ring
  have hg : (ϖ ^ (a - h) * v') ^ e = (ϖ ^ ((a - h - 1) * e) * v' ^ e) * ϖ ^ e := by
    rw [mul_pow, ← pow_mul, hd, pow_add]
    ring
  have h0 := ConeAnnihilationLemmas.comp_kill (U := U) (T.cone (t - ϖ ^ h * v)) j i (ϖ ^ e) (by
    filter_upwards [he] with n hn
    intro w
    exact ConeAnnihilationLemmas.hkill _ _ (ConeAnnihilationLemmas.cone_terms _ _ _ (fun j v => by rw [Pi.pow_apply]; exact hn j v)) j w)
    (((ψ.cone (t - ϖ ^ h * v)).lm U j ^ e) (ϖ ^ h • x))
  rw [hit, hg, mul_smul]
  show (ϖ ^ ((a - h - 1) * e) * v' ^ e) • ((ϖ ^ e • _ : (T.cone (t - ϖ ^ h * v)).L U j)).1 i = 0
  rw [h0, smul_zero]

end SmallSlopeIteration
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace SmallSlopeAbsorption
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem smul_cone_limitMap_eq_of_rel (T₁ T : ComplexTower₂ R) (f ψ : T₁.Hom T) (θ t c : ∀ n, R n)
    (hrel : ∀ i, ∃ (i' : ℕ) (h₁ : f.σ i ≤ i') (h₂ : ψ.σ i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j x,
      t n • (f.f n i).f j ((T₁.tr n h₁).f j x) = c n • (ψ.f n i).f j ((T₁.tr n h₂).f j x))
    (j : ℕ) (u : (T₁.cone θ).L U j) : t • (f.cone θ).lm U j u = c • (ψ.cone θ).lm U j u := by
  apply Subtype.ext
  funext i
  obtain ⟨i', h₁, h₂, hev⟩ := hrel i
  show t • upH U (fun n => (f.cone θ).f n i) j (u.1 (f.σ i)) = c • upH U (fun n => (ψ.cone θ).f n i) j (u.1 (ψ.σ i))
  rw [← u.2 _ _ h₁, ← u.2 _ _ h₂]
  induction u.1 i' using Submodule.Quotient.induction_on with
  | H v =>
    refine (ChangeOfWeight.Pk.up_mk_eq (U := U) (H := R)
      (fun n => t n • hm ((f.cone θ).f n i) j (hm ((T₁.cone θ).tr n h₁) j (v n)))
      (fun n => c n • hm ((ψ.cone θ).f n i) j (hm ((T₁.cone θ).tr n h₂) j (v n)))).2 ?_
    filter_upwards [hev] with n hn
    induction v n using Submodule.Quotient.induction_on with
    | H z =>
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      refine Prod.ext (hn j z.1.1) ?_
      cases j with
      | zero => exact Subsingleton.elim (α := PUnit) _ _
      | succ k => exact hn k z.1.2

theorem absorb (T : ComplexTower₂ R) (j : ℕ) {A : Type} [CommRing A] (α : A →+* ∀ n, R n) (S : Set (T.L U j)) (hS0 : 0 ∈ S)
    (hSadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hSsmul : ∀ (b : A), ∀ x ∈ S, α b • x ∈ S) (hclo : T.IsClosedInLimit U j S)
    (ϖ : A) (h a : ℕ) (hha : h < a) (hnil : ∀ i, ∃ e : ℕ, ∀ x : T.L U j, (α ϖ ^ e • x).1 i = 0)
    (H1 : ∀ x, ∃ l ∈ S, ∃ u, α ϖ ^ h • x = l + α ϖ ^ a • u) : ∀ x, α ϖ ^ h • x ∈ S := by
  have P : ∀ k x, ∃ l ∈ S, ∃ u, α ϖ ^ h • x = l + α ϖ ^ k • (α ϖ ^ h • u) := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, hS0, x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨l, hl, u, hu⟩ := ih x
      obtain ⟨l', hl', u', hu'⟩ := H1 u
      refine ⟨l + α ϖ ^ k • l', hSadd _ hl _ (by rw [← map_pow]; exact hSsmul _ _ hl'), α ϖ ^ (a - h - 1) • u', ?_⟩
      rw [hu, hu', smul_add, add_assoc, smul_smul, smul_smul, smul_smul, ← pow_add, ← pow_add, ← pow_add]
      rw [show k + 1 + h + (a - h - 1) = k + a by omega]
  intro x
  refine hclo _ fun i => ?_
  obtain ⟨e, he⟩ := hnil i
  obtain ⟨l, hl, u, hu⟩ := P e x
  refine ⟨l, hl, ?_⟩
  rw [hu]
  show l.1 i = l.1 i + (α ϖ ^ e • α ϖ ^ h • u : T.L U j).1 i
  rw [he, add_zero]

end SmallSlopeAbsorption
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerLimitFiniteness

theorem fin (hL : T.TowerLongExactSequence) (hW : T.TwLaw) (hD : T.TwDep) : T.TwFin := by
  intro R _ U A _ _ _ _ α T₁ T T₀ f g ψ t ϖ v a h e p w hha hp he hϖ hses hb1 hb hb0 ho1 ho ho0 hnil hrel hfin0 j
  obtain ⟨-, -, -, -, hc5, hc6, -⟩ := hW R U
  have hc1 := hc5 T₁ (t - α (ϖ ^ h * v))
  have hc := hc5 T (t - α (ϖ ^ h * v))
  have hc0 := hc5 T₀ (t - α (ϖ ^ h * v))
  obtain ⟨δ, -, hex⟩ := hL R U _ _ _ _ _ (hc6 T₁ T T₀ f g (t - α (ϖ ^ h * v)) hses) (hc1.1 hb1) (hc.1 hb) (hc0.1 hb0)
    (hc1.2.1 ho1) (hc.2.1 ho) (hc0.2.1 ho0)
  obtain ⟨c₀, r, y, hy⟩ := hfin0 j
  obtain ⟨s, z, hz⟩ := FiniteImageLift.fg_lift α ((g.cone (t - α (ϖ ^ h * v))).lm U j) y (fun x => by
    obtain ⟨a', ha'⟩ := hy x
    refine ⟨a', ?_⟩
    rw [← ha', Nat.cast_one, one_pow, one_smul])
  have hnilc : ∀ x ∈ IsLocalRing.maximalIdeal A, (T.cone (t - α (ϖ ^ h * v))).Nil U (α x) :=
    fun x hx => hc.2.2.2.1 _ (hnil x hx)
  have hclo := (hD R U (T.cone (t - α (ϖ ^ h * v))) j (hc.1 hb)).2.2.2.2 A α s z hnilc
  have hθ : ∀ x : (T.cone (t - α (ϖ ^ h * v))).L U j, t • x = α (ϖ ^ h * v) • x := by
    intro x
    have h1 := ConeAnnihilationLemmas.limit_smul_eq_zero_of_eventually (U := U) (T.cone (t - α (ϖ ^ h * v))) j _
      (fun i => Filter.Eventually.of_forall fun n y => ConeAnnihilationLemmas.cone_kill (T.X n i) _ j y) x
    rwa [sub_smul, sub_eq_zero] at h1
  have habs := SmallSlopeAbsorption.absorb (T.cone (t - α (ϖ ^ h * v))) j α {x | ∃ b : Fin s → A, x = ∑ l, α (b l) • z l} ⟨0, by simp⟩
    (fun x ⟨b, hb⟩ x' ⟨b', hb'⟩ => ⟨b + b', by rw [hb, hb']; simp [add_smul, Finset.sum_add_distrib]⟩)
    (fun c x ⟨b, hb⟩ => ⟨fun l => c * b l, by rw [hb]; simp [Finset.smul_sum, smul_smul, map_mul]⟩) hclo ϖ h a hha
    (fun i => by
      obtain ⟨e', he'⟩ := hnilc ϖ hϖ i
      exact ⟨e', fun x => ConeAnnihilationLemmas.comp_kill _ j i _ (he'.mono fun n hn y =>
        ConeAnnihilationLemmas.hkill _ _ (fun j v => by rw [Pi.pow_apply]; exact hn j v) j y) x⟩)
    (fun x => by
      obtain ⟨b, hb⟩ := hz x
      have hm : x - ∑ l, α (b l) • z l ∈ LinearMap.range ((f.cone (t - α (ϖ ^ h * v))).lm U j) := by
        rw [(hex j).1]
        exact hb
      obtain ⟨u, hu⟩ := hm
      refine ⟨α ϖ ^ h • ∑ l, α (b l) • z l, ⟨fun l => ϖ ^ h * b l, by simp [Finset.smul_sum, smul_smul, map_mul, map_pow]⟩,
        α ↑v⁻¹ • (ψ.cone (t - α (ϖ ^ h * v))).lm U j u, ?_⟩
      have hx : x = ∑ l, α (b l) • z l + (f.cone (t - α (ϖ ^ h * v))).lm U j u := by rw [hu]; abel
      have key := SmallSlopeAbsorption.smul_cone_limitMap_eq_of_rel (U := U) T₁ T f ψ (t - α (ϖ ^ h * v)) t (α ϖ ^ a) hrel j u
      rw [hx, smul_add, smul_comm (α ϖ ^ a), ← key, hθ, smul_smul]
      congr 2
      rw [map_mul, map_pow, mul_comm, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one])
  refine ⟨h, s, z, fun x => ?_⟩
  obtain ⟨b, hb⟩ := habs (α (ϖ ^ (e * h - h) * ↑(w ^ h)) • x)
  refine ⟨b, ?_⟩
  rw [← hb, smul_smul]
  congr 1
  rw [← map_natCast α p, hp, ← map_pow, ← map_pow, ← map_mul]
  congr 1
  rw [Units.val_pow_eq_pow_val, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left h he)]

end TowerLimitFiniteness
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem towerSmallSlope_holds : T.TowerSmallSlope := by
  intro R _ U T t ϖ v v' a h ψ hha hv hnil _ _ hψ j x
  exact SmallSlopeIteration.sm T t ϖ v v' a h ψ hha hv hnil hψ j x

theorem twFin_holds (hL : T.TowerLongExactSequence) (hW : T.TwLaw) (hD : T.TwDep) : T.TwFin :=
  TowerLimitFiniteness.fin hL hW hD

end Classicality

end
end
