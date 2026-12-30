import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Basic

noncomputable section
namespace SteinbergRankThree.Gauss.Setting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {ι μ : Type} [Finite ι] [Finite μ] {y : CMPoint} {A B : 𝓢.F.Sub ι} {X Y : x.L.Sub ι} {A' : 𝓢.F.Sub μ} {X' : x.L.Sub μ} {C D : 𝓢.F.Sub Unit}
  {U V : x.L.Sub Unit}

theorem takes_top : 𝓢.Takes y (⊤ : 𝓢.F.Sub ι) ⊤ := 𝓢.const.map_top (ι := ι) ▸ takes_const ⊤

theorem takes_bot : 𝓢.Takes y (⊥ : 𝓢.F.Sub ι) ⊥ := 𝓢.const.map_bot (ι := ι) ▸ takes_const ⊥

namespace Takes

theorem unique (a : 𝓢.Takes y A X) (b : 𝓢.Takes y A Y) : X = Y := 𝓢.incl.eq_iff.1 (a.val.symm.trans b.val)

theorem rk_eq (a : 𝓢.Takes y A X) : rk X = rk A := by rw [← 𝓢.incl.rk_eq, ← a.val, (𝓢.val y).rk_eq]

theorem mono (a : 𝓢.Takes y A X) (b : 𝓢.Takes y B Y) (l : A ≤ B) : X ≤ Y := by simpa [a.val, b.val] using (𝓢.val y).mono l

theorem excess_le_of_takes (a : 𝓢.Takes y A X) (b : 𝓢.Takes y B Y) : exc X Y ≤ exc A B := by
  rw [← 𝓢.incl.excess_hom_eq, ← a.val, ← b.val]; apply (𝓢.val y).excess_spec_le

theorem dist_le (a : 𝓢.Takes y A X) (b : 𝓢.Takes y B Y) : dist X Y ≤ dist A B := by
  rw [← 𝓢.incl.dist_eq, ← a.val, ← b.val]; apply (𝓢.val y).dist_le

protected theorem on {S} (a : 𝓢.Takes y A X) (o : On S A) : On S X := 𝓢.incl.on_iff.1 (a.val ▸ (𝓢.val y).on o)

protected theorem indep (a : 𝓢.Takes y A X) (b : 𝓢.Takes y A' X') : Indep A A' → Indep X X' := fun ⟨S, o, p⟩ => ⟨S, a.on o, b.on p⟩

protected theorem pi {A : μ → 𝓢.F.Sub ι} {X : μ → x.L.Sub ι} (a : ∀ i, 𝓢.Takes y (A i) (X i)) : 𝓢.Takes y (.pi A) (.pi X) :=
  fun Ω _ _ e ξ o k => by simp [a _ Ω e ξ o k]

protected theorem sigma {ι : μ → Type} [∀ i, Finite (ι i)] {A : ∀ i, 𝓢.F.Sub (ι i)} {X : ∀ i, x.L.Sub (ι i)} (a : ∀ i, 𝓢.Takes y (A i) (X i)) :
    𝓢.Takes y (.sigma A) (.sigma X) := fun Ω _ _ e ξ o k => by simp [a _ Ω e ξ o k]

protected theorem prod (a : 𝓢.Takes y A X) (b : 𝓢.Takes y A' X') : 𝓢.Takes y (A.prod A') (X.prod X') :=
  fun Ω _ _ e ξ o k => by simp [a Ω e ξ o k, b Ω e ξ o k]

protected theorem pow (a : 𝓢.Takes y C U) : 𝓢.Takes y (C.pow ι) (U.pow ι) := fun Ω _ _ e ξ o k => by simp [a Ω e ξ o k]

protected theorem reindex (a : 𝓢.Takes y A X) (r : ι ≃ μ) : 𝓢.Takes y (A.reindex r) (X.reindex r) := fun Ω _ _ e ξ o k => by simp [a Ω e ξ o k]

protected theorem perm (a : 𝓢.Takes y A X) (g) : 𝓢.Takes y (perm g A) (perm g X) := fun Ω _ _ e ξ o k => by simp [a Ω e ξ o k]

protected theorem tens (a : 𝓢.Takes y A X) (b : 𝓢.Takes y A' X') (i : Indep A A') : 𝓢.Takes y (A.tens A') (X.tens X') :=
  fun Ω _ _ e ξ o k => by rw [ξ.map_tens i, a Ω e ξ o k, b Ω e ξ o k]; exact (e.toPoint.map_tens (a.indep b i)).symm

theorem inf_pow (a : 𝓢.Takes y A X) (b : 𝓢.Takes y C U) (i : Indep A C) : 𝓢.Takes y (A ⊓ C.pow ι) (X ⊓ U.pow ι) :=
  fun Ω _ _ e ξ o k => by simp [ξ.map_inf_pow i, a Ω e ξ o k, b Ω e ξ o k]

theorem sup_pow (a : 𝓢.Takes y A X) (b : 𝓢.Takes y C U) (i : Indep A C) : 𝓢.Takes y (A ⊔ C.pow ι) (X ⊔ U.pow ι) :=
  fun Ω _ _ e ξ o k => by simp [ξ.map_sup_pow i, a Ω e ξ o k, b Ω e ξ o k]

theorem inf_of_indep (a : 𝓢.Takes y C U) (b : 𝓢.Takes y D V) (i : Indep C D) : 𝓢.Takes y (C ⊓ D) (U ⊓ V) :=
  fun Ω _ _ e ξ o k => by simp [ξ.map_inf_of_indep i, a Ω e ξ o k, b Ω e ξ o k]

theorem sup_of_indep (a : 𝓢.Takes y C U) (b : 𝓢.Takes y D V) (i : Indep C D) : 𝓢.Takes y (C ⊔ D) (U ⊔ V) :=
  fun Ω _ _ e ξ o k => by simp [ξ.map_sup_of_indep i, a Ω e ξ o k, b Ω e ξ o k]

theorem inf_of_rk (a : 𝓢.Takes y A X) (b : 𝓢.Takes y B Y) (r : rk (X ⊓ Y) ≤ rk (A ⊓ B)) : 𝓢.Takes y (A ⊓ B) (X ⊓ Y) := fun Ω _ _ e ξ o k =>
  ξ.eq_of_le (by rw [e.map_inf, ← a Ω e ξ o k, ← b Ω e ξ o k]; exact le_inf (ξ.mono inf_le_left) (ξ.mono inf_le_right)) ((e.rk_eq _).trans_le r)

theorem sup_of_rk (a : 𝓢.Takes y A X) (b : 𝓢.Takes y B Y) (r : rk (A ⊔ B) ≤ rk (X ⊔ Y)) : 𝓢.Takes y (A ⊔ B) (X ⊔ Y) := fun Ω _ _ e ξ o k =>
  ξ.eq_of_ge (by rw [e.map_sup, ← a Ω e ξ o k, ← b Ω e ξ o k]; exact sup_le (ξ.mono le_sup_left) (ξ.mono le_sup_right)) (r.trans (e.rk_eq _).ge)

theorem image_of_rk (a : 𝓢.Takes y A X) (f : x.L.Map ι μ) (r : rk ((𝓢.const.onMap f).image A) ≤ rk (f.image X)) :
    𝓢.Takes y ((𝓢.const.onMap f).image A) (f.image X) := fun Ω _ _ e ξ o k =>
  ξ.eq_of_ge (by rw [e.map_image, ← a Ω e ξ o k]; exact ξ.image_le (o.toPPoint.graph f) A) (r.trans (e.rk_eq _).ge)

protected theorem image (a : 𝓢.Takes y A X) {f : x.L.Map ι μ} (i : Function.Injective f) : 𝓢.Takes y ((𝓢.const.onMap f).image A) (f.image X) :=
  a.image_of_rk f (by rw [Lin.Map.rk_image_eq (f := f) (h := i), a.rk_eq]; apply Lin.Map.rk_image_le)

protected theorem preimage (a : 𝓢.Takes y A X) {f : x.L.Map μ ι} (s : Function.Surjective f) :
    𝓢.Takes y ((𝓢.const.onMap f).preimage A) (f.preimage X) := fun Ω _ _ e ξ o k => by
  rw [e.map_preimage, ← a Ω e ξ o k]; exact ξ.map_preimage (o.toPPoint.graph f) A 
    ((Lin.Map.surjective_iff _).2 (by simpa [f.surjective_iff.1 s] using (e.map_image (f := f) (X := ⊤)).symm))

theorem of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {B : I → 𝓢.F.Sub ι} {Y : I → x.L.Sub ι} (h : ∀ i, 𝓢.Takes y (B i) (Y i))
    (a : Tendsto B l (𝓝 A)) (b : Tendsto Y l (𝓝 X)) : 𝓢.Takes y A X := fun Ω _ _ e ξ o k =>
  tendsto_nhds_unique (((ξ.toPPoint ⊤).tendsto (.of_forall fun _ => trivial) trivial a).congr fun i => h i Ω e ξ o k)
    ((e.toEmb.isometry.continuous.tendsto _).comp b)

end Takes

theorem takes_act (g : Gt) : 𝓢.Takes y (𝓢.v.act g A) X ↔ 𝓢.Takes (g • y) A X := by
  rw [← ρ_eq]
  refine ⟨fun t => ?_, fun t => x.frob_zero X ▸ t.moves (φ := x.shift g) (W.moves_one g y) (zpow_zero _).symm⟩
  simpa [x.frob_zero, ρ] using t.moves (φ := (x.shift g)⁻¹) (j := 0) (W.moves_one g y).inv (inv_one.trans (zpow_zero _).symm)

namespace Regular

protected theorem pi {A : μ → 𝓢.F.Sub ι} (a : ∀ i, 𝓢.Regular (A i)) : 𝓢.Regular (.pi A) := fun y f => ⟨_, .pi fun i => (a i y f).choose_spec⟩

protected theorem sigma {ι : μ → Type} [∀ i, Finite (ι i)] {A : ∀ i, 𝓢.F.Sub (ι i)} (a : ∀ i, 𝓢.Regular (A i)) : 𝓢.Regular (.sigma A) :=
  fun y f => ⟨_, .sigma fun i => (a i y f).choose_spec⟩

protected theorem prod (a : 𝓢.Regular A) (b : 𝓢.Regular A') : 𝓢.Regular (A.prod A') := fun y f => ⟨_, (a y f).choose_spec.prod (b y f).choose_spec⟩

protected theorem pow (a : 𝓢.Regular C) : 𝓢.Regular (C.pow ι) := fun y f => ⟨_, (a y f).choose_spec.pow⟩

protected theorem reindex (a : 𝓢.Regular A) (r : ι ≃ μ) : 𝓢.Regular (A.reindex r) := fun y f => ⟨_, (a y f).choose_spec.reindex r⟩

protected theorem perm (a : 𝓢.Regular A) (g) : 𝓢.Regular (perm g A) := fun y f => ⟨_, (a y f).choose_spec.perm g⟩

protected theorem tens (a : 𝓢.Regular A) (b : 𝓢.Regular A') (i : Indep A A') : 𝓢.Regular (A.tens A') :=
  fun y f => ⟨_, (a y f).choose_spec.tens (b y f).choose_spec i⟩

theorem inf_pow (a : 𝓢.Regular A) (b : 𝓢.Regular C) (i : Indep A C) : 𝓢.Regular (A ⊓ C.pow ι) :=
  fun y f => ⟨_, (a y f).choose_spec.inf_pow (b y f).choose_spec i⟩

theorem sup_pow (a : 𝓢.Regular A) (b : 𝓢.Regular C) (i : Indep A C) : 𝓢.Regular (A ⊔ C.pow ι) :=
  fun y f => ⟨_, (a y f).choose_spec.sup_pow (b y f).choose_spec i⟩

theorem inf_of_indep (a : 𝓢.Regular C) (b : 𝓢.Regular D) (i : Indep C D) : 𝓢.Regular (C ⊓ D) :=
  fun y f => ⟨_, (a y f).choose_spec.inf_of_indep (b y f).choose_spec i⟩

theorem sup_of_indep (a : 𝓢.Regular C) (b : 𝓢.Regular D) (i : Indep C D) : 𝓢.Regular (C ⊔ D) :=
  fun y f => ⟨_, (a y f).choose_spec.sup_of_indep (b y f).choose_spec i⟩

protected theorem image (a : 𝓢.Regular A) {f : x.L.Map ι μ} (i : Function.Injective f) : 𝓢.Regular ((𝓢.const.onMap f).image A) :=
  fun y f => ⟨_, (a y f).choose_spec.image i⟩

protected theorem preimage (a : 𝓢.Regular A) {f : x.L.Map μ ι} (s : Function.Surjective f) : 𝓢.Regular ((𝓢.const.onMap f).preimage A) :=
  fun y f => ⟨_, (a y f).choose_spec.preimage s⟩

theorem translate (a : 𝓢.Regular A) (g : Gt) : 𝓢.Regular (𝓢.v.act g A) := 𝓢.ρ_eq g A ▸ a.act (x.shift g)

end Regular

theorem isClosed_regular : IsClosed {A : 𝓢.F.Sub ι | 𝓢.Regular A} := IsSeqClosed.isClosed fun B A r t y f => by
  choose Y h using fun n => r n y f
  have c : CauchySeq Y := cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (h n.1).dist_le (h n.2)) (cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq))
  exact (cauchySeq_tendsto_of_complete c).imp fun _ => .of_tendsto h t

end SteinbergRankThree.Gauss.Setting
