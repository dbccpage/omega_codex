import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.Ultraproduct
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.Ultraproduct

noncomputable section

namespace SteinbergRankThree.Limit
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Half Filter Topology

variable {L L' : Lin} [World L] [World L']

theorem exists_toUPow {𝒯 c} (Λ : ModelUltralimit 𝒯 (fun _ => L) c L') :
    ∃ j : SitedFieldEmbedding L' (FieldUltrapower 𝒯 L), ∀ {ι : Type} [Finite ι] {Y} {X : L'.Sub ι}, Λ.To Y X → j X = ulim 𝒯 Y := by
  choose Y y using fun {ι : Type} [Finite ι] (X : L'.Sub ι) => Λ.exists_to X
  have e {ι : Type} [Finite ι] {Z} {X : L'.Sub ι} (t : Λ.To Z X) : ulim 𝒯 (Y X) = ulim 𝒯 Z := ultralimit_eq_iff.2 ((y X).dist_zero t)
  exact ⟨⟨⟨.mk' (fun X => ulim 𝒯 (Y X)) (fun X Z => by simp [e ((y X).inf (y Z))]) (fun f X => by simp [e ((y X).map f)])
    fun f X => by simp [e ((y X).comap f)], fun X => rk_ultralimit_eq (y X).tendsto_rk⟩, fun g X => (e (Λ.to_perm g (y X))).trans (ultralimit_perm ..)⟩, e⟩

variable [Datum]

theorem exists_coef {F : Type} [Field F] [NumberField F] (f : F →+* Cl) : ∃ 𝕜 : Coef, ∀ x, f x ∈ 𝕜 :=
  let b := Module.finBasis ℚ F
  (Coef.exists_subset (Set.finite_range (f ∘ b))).imp fun 𝕜 h x => by
    rw [← b.sum_repr x, map_sum]
    exact sum_mem fun i _ => by rw [Rat.smul_def, map_mul, map_ratCast]; exact mul_mem (SubfieldClass.ratCast_mem ..) (h ⟨i, rfl⟩)

variable {π : IteratedLimitData} {K : π.I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (V : π.Field (K ·.2))
  (Λ : ModelUltralimit π.𝒯 (fun _ => L) (fun n => π.e n) L')

omit [Datum] in
theorem IteratedLimitData.hasLim {ι : Type} [Finite ι] (Y : ℕ → ℕ → L.Sub ι) : HasLim fun p : ℕ × π.I => Y p.1 (π.t p.2) :=
  .comp (K := fun _ => L) Y.uncurry (Prod.map id π.t)

omit [Datum] in
theorem IteratedLimitData.Field.exists_hat (x : ∀ i, Point L (K i)) : ∃ hat : Point (FieldUltrapower π.𝒱 L') V.prod.K, ∀ {ι : Type} [Finite ι] {Y : ℕ → ℕ → L.Sub ι} {X},
    (∀ m, Λ.To (Y m) (X m)) → hat (ulim π.𝒱 X) = V.prod.lim fun p => x p.2 (Y p.1 (π.t p.2)) := by
  obtain ⟨j, h⟩ := exists_toUPow Λ
  let y := Point.uprod π.pairs fun p => x p.2
  let k := (FieldUltraproduct.flatten π.𝒱 (fun _ => π.𝒰) fun _ _ => L).comp (((FieldUltraproduct.reindex (fun _ => L) π.tendsto).comp j).upow π.𝒱)
  refine ⟨⟨⟨V.prod.point.toLax.comp (y.toLax.comp k.toLax), by simp⟩, by simp⟩, fun {ι _ Y X} t => ?_⟩
  have := π.hasLim Y
  have e : k (ulim π.𝒱 X) = ulim π.pairs fun p => Y p.1 (π.t p.2) := by
    rw [← FieldUltraproduct.flatten_ultralimit (M := fun _ _ => L) fun m i => Y m (π.t i)]; simp [k, h (t _), -FieldUltraproduct.flatten_ultralimit]
  change V.prod.point (y (k _)) = _
  rw [e, Point.uprod_ultralimit]; rfl

variable [∀ i, AdicField π.old (K i)] {W : AllFields π.τ L}

theorem IteratedLimitData.Field.exists_deep (D : ∀ i, Deep W π.𝒲 (K i)) (T : Tests L')
    (lim : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X θ}, Λ.To Y X → 0 < θ →
      Tendsto (fun i => test (θ * π.e (π.t i)) f ((D i).hat (udiag π.𝒲 L (Y (π.t i))))) π.𝒰 (𝓝 (T θ f X)))
    (neutral : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X θ}, Neutral X → 0 < θ → T θ f X = rk (X.map f)) :
    ∃ D' : Deep (.stretch Λ fun _ => W) π.𝒱 V.prod.K, (∀ x, ∀ᶠ i in π.𝒰, (D i).num x = D'.num x) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ℕ → L'.Sub ι) {θ}, 0 < θ →
        Tendsto (fun m => T θ f (X m)) π.𝒱 (𝓝 (test θ f (D'.hat (ulim π.𝒱 X)))) := by
  obtain ⟨x, hx⟩ : ∃ x : ∀ i, Point L (K i), ∀ i {ι : Type} [Finite ι] (X : L.Sub ι), x i X = (D i).hat (udiag π.𝒲 L X) :=
    ⟨fun i => ((D i).hat.toPPoint ⊤).after (udiag π.𝒲 L) fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  obtain ⟨hat, h⟩ := V.exists_hat Λ x
  obtain ⟨num, n⟩ := Place.exists_num π.𝒰 fun i => (D i).num
  have l {ι : Type} [Finite ι] (Y : ℕ → ℕ → L.Sub ι) : HasLim fun p : ℕ × π.I => x p.2 (Y p.1 (π.t p.2)) := (π.hasLim Y).point fun p => x p.2
  have tests {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ℕ → L'.Sub ι) {θ} (p : 0 < θ) :
      Tendsto (fun m => T θ f (X m)) π.𝒱 (𝓝 (test θ f (hat (ulim π.𝒱 X)))) := by
    choose Y y using fun m => Λ.exists_to (X m)
    have := l Y
    have t := V.prod.tendsto_test_lim f (fun p => x p.2 (Y p.1 (π.t p.2))) p
    rw [← h y] at t
    exact (closed_nhds_basis _).tendsto_right_iff.2 fun s ⟨m, c⟩ =>
      (eventually_uiter.1 (t.eventually_mem m)).mono fun m k => c.mem_of_tendsto (lim f (y m) p) (by simpa only [hx] using! k)
  refine ⟨⟨π.free, hat, fun {α _ X Y} a b => ?_, num, fun j ι R a adm b => ?_⟩, n, tests⟩
  · refine (eq_of_le_of_rk_le (sup_le (hat.mono (by gcongr; simp)) (hat.mono (by gcongr; simp))) ?_).symm
    rw [hat.rk_eq, Emb.rk_eq, Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← Lax.map_prod, ← neutral _ (Class.prod _ a b) one_pos,
      tendsto_const_nhds_iff.1 (tests _ (fun _ => X.prod Y) one_pos)]
    exact test_le_rk_map ..
  obtain ⟨𝕜, m⟩ := exists_coef (num.comp j)
  have o : Ordinary fun i => (a i).map (num.comp j) := ⟨b, 𝕜, .of_forall fun _ _ _ => m _⟩
  refine (h fun m => Wide.to_stretch Λ π.e _ _ (R.slice m) (adm m)).trans ?_
  have := l fun m t => ((W.wide j).act (((R.slice m).term t).kernel fun i => a (m, t, i))).graph
  refine (V.to_ordMap R o).lim_eq ?_
  have e : ∀ᶠ p : ℕ × π.I in π.pairs, (Adic.Admissible fun i : π.τ => a (p.1, π.t p.2, i)) ∧ (D p.2).num.comp j = num.comp j :=
    eventually_uiter.2 (.of_forall fun m => (π.tendsto.eventually (adm m).term).and (Place.eventually_comp n j))
  filter_upwards [e, IteratedLimitData.ordinary o] with p ⟨adm, e⟩ o
  rw [← e] at o; rw [← e, hx]
  exact (D p.2).hat_act j (IteratedLimitData.chart R p) (fun x => a (π.index p x)) (fun _ => adm) o.bounded

end SteinbergRankThree.Limit
