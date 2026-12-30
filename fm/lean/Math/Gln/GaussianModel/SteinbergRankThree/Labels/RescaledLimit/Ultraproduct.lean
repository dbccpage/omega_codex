import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.OperatorLimits
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Limit
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section

namespace SteinbergRankThree.Limit
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Half Filter Topology

structure IteratedLimitData where
  τ : Scale
  (𝒲 𝒯 𝒱 : Ultrafilter ℕ)
  free : (𝒱 : Filter ℕ) ≤ atTop
  e : ℕ → ℕ+
  I : Type
  𝒰 : Ultrafilter I
  t : I → ℕ
  tendsto : Tendsto t 𝒰 𝒯

namespace IteratedLimitData
variable (π : IteratedLimitData)

abbrev old : Scale := π.τ.outer π.𝒲

abbrev new : Scale := (π.τ.stretch π.𝒯 π.e).outer π.𝒱

abbrev pairs : Ultrafilter (ℕ × π.I) := uiter π.𝒱 fun _ => π.𝒰

abbrev order (p : ℕ × π.I) : ℕ := π.e (π.t p.2)

abbrev index (p : ℕ × π.I) (x : π.old) : π.new := (p.1, π.t p.2, x.2)

instance : Unbounded (π.𝒱 : Filter ℕ) := ⟨id, π.free⟩

variable {π} {ι κ : π.new → Type}

theorem eventually {q : π.new → Prop} (h : ∀ᶠ x in π.new.𝒰, q x) : ∀ᶠ p in π.pairs, ∀ᶠ x in π.old.𝒰, q (π.index p x) :=
  eventually_uiter.2 <| (Scale.eventually_outer.1 h).mono fun _ h => (π.tendsto.eventually (Scale.eventually_stretch.1 h)).mono fun _ h =>
    Scale.eventually_outer.2 (.of_forall fun _ => h)

@[simps sites] def chart (R : Chart ι) (p : ℕ × π.I) : Chart fun x => ι (π.index p x) :=
  ⟨R.sites, fun x => R.Copy (π.index p x), fun x => R.emb (π.index p x), R.inj⟩

variable (π) in
structure Field (K : ℕ × π.I → Lin) [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] where
  prod : ValuedProd π.pairs K fun p => π.order p
  scaled : Scaled prod

variable {K : ℕ × π.I → Lin} [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)]

instance [ValuedLimits] : Nonempty (π.Field K) :=
  have p (p) : (0 : ℝ) < π.order p := mod_cast PNat.pos _
  let ⟨V, h⟩ := exists_valuedProd π.pairs K (.of_forall p); ⟨V, p, h⟩

variable [Datum]

theorem ordinary {a : ∀ x, Matrix (ι x) (κ x) Cl} : Ordinary a → ∀ᶠ p in π.pairs, Ordinary fun x => a (π.index p x)
  | ⟨⟨C, b⟩, 𝕜, c⟩ => by
    filter_upwards [eventually b, eventually c] with p b c
    exact ⟨⟨C * π.order p, by simpa [mul_assoc] using b⟩, 𝕜, c⟩

variable [∀ p, AdicField π.old (K p)] (V : π.Field K) (R : Chart ι) {a : ∀ x, Matrix (ι x) (ι x) Cl} {r : ℝ}

variable (K) in
def terms (a : ∀ x, Matrix (ι x) (ι x) Cl) (p) : (K p).Map Unit Unit := ordMap (K p) (chart R p) fun x => a (π.index p x)

theorem near_terms (h : Ordinary a) (l : ∀ᶠ x in π.new.𝒰, ∀ u v, ‖a x u v‖ ≤ (ℓ : ℝ) ^ (-r * π.new.N x)) :
    ∀ ε > 0, ∀ᶠ p in π.pairs, NearDivisible ε (r * π.order p) (terms K R a p) := fun ε q => by
  filter_upwards [ordinary h, eventually l] with p h l
  rw [terms, ordMap_eq _ h]
  exact Divisible.near (AdicField.act_le _ h (by simpa [mul_assoc] using l)) q

namespace Field

def act (k : ∀ x, π.new.BasisConfiguration x → π.new.BasisConfiguration x → Cl) : V.prod.K.Map Unit Unit :=
  limMap V.prod fun p => AdicAction.matrices.act fun x => k (π.index p x)

theorem to_act (h : Ordinary a) : HasOperatorLimit₂ V.prod (terms K R a) (V.act (R.kernel a)) := by
  obtain ⟨c, q, l⟩ := h.exists_le
  obtain ⟨b, t, -⟩ := V.scaled.exists_to R.sites.countable_toSet (.of_forall fun p => on_ordMap (chart R p) _)
    (near_terms R (r := -Real.logb ℓ c) h (by
      have : (1 : ℝ) < ℓ := one_lt_ell
      simpa only [neg_neg, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_logb (by linarith) this.ne' q, Real.rpow_natCast]))
  have e := (ordinary h).mono fun p => ordMap_eq (K := K p) (chart R p)
  exact (t.congr e).to_limMap.congr (e.mono fun _ => .symm)

theorem divisible_act (h : Ordinary a) (l : ∀ᶠ x in π.new.𝒰, ∀ u v, ‖a x u v‖ ≤ (ℓ : ℝ) ^ (-r * π.new.N x)) : Divisible r (V.act (R.kernel a)) :=
  (V.to_act R h).divisible V.scaled (near_terms R h l)

instance adicField : AdicField π.new V.prod.K where
  matrices :=
  { act := V.act
    act_unit := (V.to_act _ .one).unique .one (.of_forall fun _ => ordMap_unit)
    act_congr R _ _ h k e := (V.to_act R h).unique (V.to_act R k) ((eventually e).mono fun _ => ordMap_congr _)
    act_add R _ _ h k := (V.to_act R (h.add k)).unique ((V.to_act R h).add (V.to_act R k)) (by
      filter_upwards [ordinary h, ordinary k] with p h k using ordMap_add _ h k)
    act_mul R _ _ h k := (V.to_act R (h.mul k)).unique ((V.to_act R h).mul (V.to_act R k)) (by
      filter_upwards [ordinary h, ordinary k] with p h k using ordMap_mul _ h k)
    act_tens R R' d _ _ h k := (V.to_act _ (h.kronecker k)).unique ((V.to_act R h).mul (V.to_act R' k)) (by
      filter_upwards [ordinary h, ordinary k] with p h k using ordMap_kronecker (chart R p) (chart R' p) d h k)
    perm_act R g _ h := by
      rw [← ((V.to_act R h).perm g).unique (V.to_act (R.move g) h) (.of_forall fun p => perm_ordMap (chart R p) g _)]; simp }
  act_null R _ h n := Divisible.eq_zero fun r => V.divisible_act R h (by
    simpa only [Real.rpow_def_of_pos (show (0 : ℝ) < ℓ from ell_pos), ← mul_assoc] using nullMatrix_iff.1 n _)
  toSaturatedField := inferInstance
  dvd n := let ⟨p⟩ := nonempty_of_neBot (π.pairs : Filter (ℕ × π.I))
    let ⟨_, h⟩ := (Scale.eventually_outer.1 (AdicField.dvd (K p) n)).exists
    Scale.eventually_outer.2 (.of_forall fun _ => Scale.eventually_stretch.2 (.of_forall fun _ => h.mono fun _ h => h.mul_left _))
  act_le R _ _ := V.divisible_act R

theorem to_ordMap (h : Ordinary a) : HasOperatorLimit₂ V.prod (terms K R a) (ordMap V.prod.K R a) := ordMap_eq (K := V.prod.K) R h ▸ V.to_act R h

end Field
end IteratedLimitData
end SteinbergRankThree.Limit
