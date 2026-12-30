import Gln.GaussianModel.Ramanujan.Lifting.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Pullback
import Gln.GaussianModel.Ramanujan.Cycles.BundleProducts

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Variety Function Filter Topology Finsupp

variable {k : Type} [Field k] {P Y : Variety k} {M : Type} [AddCommGroup M] [Module ℝ M] {w : P.Mod → ℝ} {V N : P.Mod} {S : Set P.Point}

abbrev IsWeight (S : Set P.Point) (w : P.Mod → ℝ) : Prop := IsFamily S fun _ => w

theorem over_tensor {x : P.Point} (o : V.Over x) (N : P.Mod) [Module.Finite P.A N] : (V.tensor N).Over x :=
  have := o.finite
  ⟨inferInstance, fun a m v => by induction v using TensorProduct.inductionOn <;> simp_all [TensorProduct.smul_tmul', o.kills a m]⟩

section
variable {J : Ideal P.A} [P.Homog J] {W : (P.cut J).Mod}

theorem bijective_fromPush (W : (P.cut J).Mod) : Bijective ((P.cutMap J).fromPush W) :=
  ⟨Map.fromPush_injective _ _ injective_id, Map.fromPush_surjective _ _ surjective_id⟩

theorem over_push {y} (o : W.Over y) : ((P.cutMap J).push W).Over ((P.cutMap J).pt y) :=
  have : RingHomSurjective (P.cutMap J).ring := ⟨Ideal.Quotient.mk_surjective⟩
  ⟨(LinearMap.finite_iff_of_bijective _ (bijective_fromPush W)).2 o.finite, fun _ m _ =>
    (bijective_fromPush W).1 ((LinearMap.map_smulₛₗ ..).trans ((o.kills _ (core_le (I := y.ideal.comap (P.cutMap J).ring) m) _).trans (map_zero _).symm))⟩

theorem null_push (n : (P.cut J).Null W) : P.Null ((P.cutMap J).push W) := fun m _ i =>
  (n ((P.cutMap J).fromPush W m) _ (Ideal.mem_map_of_mem _ i)).imp fun _ e =>
    (bijective_fromPush W).1 (by rw [LinearMap.map_smulₛₗ, map_pow, map_zero]; exact e)

theorem IsWeight.push (h : IsWeight S w) : IsWeight ((P.cutMap J).pt ⁻¹' S) fun W => w ((P.cutMap J).push W) :=
  ⟨fun m o n => h.null m (over_push o) (null_push n), fun _ _ m o i e s =>
    h.exact _ _ m (over_push o) (Map.pushMap_injective _ i) (Map.pushMap_exact _ e) (Map.pushMap_surjective _ s), fun _ _ _ => rfl⟩

theorem le_pt_cut (y : (P.cut J).Point) : J ≤ ((P.cutMap J).pt y).ideal := (Map.le_pt _).2 ((Ideal.map_quotient_self J).trans_le bot_le)

end

variable [P.Projective] [Y.Projective]

theorem weighted_spec {T : Set P.Point} (h : IsWeight T w) (le : S ⊆ T) (up : IsUpperSet S) {m : P.Point → M} (const : ∀ x ∈ S, ∀ y, x ≤ y → m x = m y) :
    Variety.IsAdditive S (weighted S w m) ∧ ∀ y ∈ S, ∀ V : P.Mod, V.Over y → weighted S w m V = w V • m y :=
  Classical.epsilon_spec <| IsFamily.exists_additive (l := fun y V => w V • m y) ⟨fun s o n => by rw [h.null (le s) o n, zero_smul],
    fun f g s o i e t => by rw [h.exact f g (le s) o i e t, add_smul], fun s l _ => by rw [const _ s _ l]⟩

theorem IsWeight.of_additive {l : P.Mod → ℝ} (h : Variety.IsAdditive S l) (up : IsUpperSet S) (e : ∀ x ∈ S, ∀ V : P.Mod, V.Over x → l V = w V) :
    IsWeight S w :=
  ⟨fun m o n => e _ m _ o ▸ h.null n, fun {x} _ _ _ f g m o i t s => by
    rw [← e x m _ o, ← e x m _ (o.left ⟨f, g, i, t, s⟩), ← e x m _ (o.right ⟨f, g, i, t, s⟩), h.exact f g (o.on.mono (up.Ici_subset m)) i t s], fun _ _ _ => rfl⟩

theorem IsWeight.tensor (h : IsWeight S w) (up : IsUpperSet S) [Module.Finite P.A N] (fl : P.FlatOn S N) : IsWeight S fun V => w (V.tensor N) :=
  have e := weighted_spec h le_rfl up (m := fun _ => (1 : ℝ)) (by simp)
  .of_additive (e.1.tensor .of_finite fl) up fun x m _ o => (e.2 x m _ (over_tensor o N)).trans (mul_one _)

theorem altSum_tor_tensor (f : Map Y P) {T : Set Y.Point} {l : Y.Mod → M} (hl : Variety.IsAdditive T l) (fin : FinOn T (f.tor V)) [Module.Finite P.A N]
    (fl : P.FlatOn S N) (into : ∀ y, f.pt y ∈ S) : Variety.altSum l (f.tor (V.tensor N)) = Variety.altSum (fun W => l (W.tensor (f.pull N))) (f.tor V) := by
  obtain ⟨K, e, flat, -, -, -, res⟩ := V.exists_flat_chain
  have fl' : Y.FlatOn .univ (f.pull N) := (fl.pull f).mono fun y _ => into y
  have like := (res .univ).like_tor (T := f.rightExact) (U := .univ) (Set.mapsTo_univ ..) fun n => RightExact.acyclic_of_flat (flat n)
  have like' := Chain.Resolves.like_tor (K := K.tensor N) (e := Mod.tensorMap e (𝟙 N)) (S := S) (T := f.rightExact) (U := .univ)
    ⟨fun m => by induction m using TensorProduct.inductionOn <;> simp_all [(res S).zero], (res S).surj.rTensor N, fl.exactOn_rTensor (res S).first, fun n => fl.exactOn_rTensor ((res S).exact n)⟩
    (fun y _ => into y) fun n => RightExact.acyclic_of_flatOn (flatOn_of_flat.tensor fl) fun y _ => into y
  have acyclic := RightExact.acyclic_of_injOn (T := (f.pull N).rightExact) (U := .univ) fun _ _ u i => fl'.injOn_rTensor (.of_injective i)
  have iso := Chain.Hom.like (K := (K.tensor N).map f.rightExact.1) (L := (K.map f.rightExact.1).map (f.pull N).rightExact.1) (U := .univ)
    ⟨fun n => (f.pullTensor _ _).hom, fun n m => congr($(show f.pullMap (Mod.tensorMap (K.d n) (𝟙 N)) ≫ (f.pullTensor _ _).hom =
      (f.pullTensor _ _).hom ≫ Mod.tensorMap (f.pullMap (K.d n)) (𝟙 _) from f.pull_ext fun m => by induction m using TensorProduct.inductionOn <;> simp_all) m).symm⟩
    fun _ => .of_bijective ((Mod.isIso_iff (f.pullTensor _ _).hom).1 inferInstance)
  have each (n) : FinOn T ((f.pull N).rightExact.tor ((K.map f.rightExact.1).H n)) := ⟨Nat.rec ⟨((fin.of_like like).each n).coherent.tensor .of_finite, fun _ m => ((fin.of_like like).each n).supp (supp_tensor_subset m).1⟩
    fun i _ => .of_null ((acyclic _).null i), eventually_atTop.2 ⟨1, fun | i + 1, _ => (acyclic _).null i⟩⟩
  rw [← (RightExact.finOn_map (fun _ => acyclic _) each (fin.of_like like).null).altSum_like hl fun n => ((like' n).trans (iso n)).symm,
    RightExact.altSum_map (fun _ => acyclic _) each (fin.of_like like).null hl, fin.altSum_like (hl.tensor .of_finite (fl'.mono le_top)) like]
  exact altSum_congr fun n => altSum_eq_first fun i => hl.null ((acyclic _).null i)

variable {Γ : Type} [Group Γ] {π : P.Covering Γ} [π.Smooth] {x y z : P.Point} (hz : z ∈ π.Z) (hx : x ∈ π.Z)

include hx in
theorem finOn_tor (f : Map Y P) (o : V.Over x) : FinOn (f.pt ⁻¹' .Ici x) (f.tor V) :=
  f.finOn_tor (n := P.dim) o.on fun y l => Covering.Smooth.projDimLE V y (Covering.mem_Z_of_le hx l)

include hz hx

namespace IsWeight
variable (h : IsWeight π.Z w)
include h

omit [π.Smooth] in
theorem sorted : letI i := P.cutMap z.ideal
    Variety.IsAdditive (i.pt ⁻¹' .Ici x) (sorted π w z x) ∧ ∀ y, x ≤ i.pt y → ∀ W : (P.cut z.ideal).Mod, W.Over y →
      sorted π w z x W = w (i.push W) • single (π.move z (i.pt y) * (π.move x (i.pt y))⁻¹) 1 :=
  weighted_spec h.push (fun _ => Covering.mem_Z_of_le hx) (fun _ _ l m => le_trans m (Map.pt_mono _ l)) fun y m _ l => by
    rw [← π.move_mul hx m (Map.pt_mono _ l), ← π.move_mul hz (le_pt_cut y) (Map.pt_mono _ l)]; simp [mul_assoc]

theorem cross_eq (o : V.Over y) (le : x ≤ y) (F : Γ → M) {l : (P.cut z.ideal).Mod → M} (hl : Variety.IsAdditive ((P.cutMap z.ideal).pt ⁻¹' .Ici y) l)
    (e : letI i := P.cutMap z.ideal
      ∀ u, y ≤ i.pt u → ∀ W : (P.cut z.ideal).Mod, W.Over u → l W = w (i.push W) • F (π.move z (i.pt u) * (π.move x (i.pt u))⁻¹)) :
    linearCombination ℝ F (cross π w z x V) = Variety.altSum l ((P.cutMap z.ideal).tor V) := by
  have fin := finOn_tor (Covering.mem_Z_of_le hx le) (P.cutMap z.ideal) o
  obtain ⟨add, val⟩ := h.sorted hz hx
  refine (map_altSum _ (fin.zero add)).trans (altSum_congr fun n => ((add.mono fun _ => le.trans).map (linearCombination ℝ F)).eq hl (fin.each n) fun u m g => ?_)
  have m := (fin.each n).supp m
  rw [e u m _ (u.over.twist g), val u (le.trans m) _ (u.over.twist g)]; simp

theorem cross_null (n : P.Null V) : cross π w z x V = 0 := altSum_eq_zero fun i => (h.sorted hz hx).1.null (RightExact.null_of_null n i)

theorem cross_exact {U W : P.Mod} {f : U ⟶ V} {g : V ⟶ W} (o : V.Over x) (s : Tor.Short f g) : cross π w z x V = cross π w z x U + cross π w z x W :=
  RightExact.altSum_tor_add s (h.sorted hz hx).1 (finOn_tor hx _ (o.left s.isExt)) (finOn_tor hx _ (o.right s.isExt))

theorem cross_spec (o : V.Over y) (le : x ≤ y) (F : Γ → M) :
    linearCombination ℝ (fun γ => F (γ * π.move x y)) (cross π w z x V) = linearCombination ℝ F (cross π w z y V) := by
  have hy := Covering.mem_Z_of_le hx le
  obtain ⟨add, val⟩ := h.sorted hz hy
  refine (h.cross_eq hz hx o le _ (add.map (linearCombination ℝ F)) fun u l W o => ?_).trans (map_altSum _ ((finOn_tor hy _ o).zero add)).symm
  rw [val u l W o, ← π.move_mul hx le l]; simp [mul_assoc]

theorem cross_tensor (o : V.Over x) [Module.Finite P.A N] (fl : P.FlatOn π.Z N) : cross π w z x (V.tensor N) = cross π (fun W => w (W.tensor N)) z x V := by
  obtain ⟨add, val⟩ := h.sorted hz hx
  have into (y) := Covering.mem_Z_of_le hz (le_pt_cut (J := z.ideal) y)
  refine (altSum_tor_tensor _ add (finOn_tor hx _ o) fl into).trans (((h.tensor (fun _ _ l m => Covering.mem_Z_of_le m l) fl).cross_eq hz hx o le_rfl
    (single · (1 : ℝ)) (add.tensor .of_finite ((fl.pull _).mono fun y _ => into y)) fun u l W o => ?_).symm.trans (by simp [linearCombination_apply]))
  rw [val u l _ (over_tensor o _)]; congr 1
  obtain ⟨L, hL, e⟩ := h.exists_additive
  have o' := over_tensor (over_push o) N
  rw [← e _ (into u) _ o', ← e _ (into u) _ (over_push (over_tensor o _))]
  exact ((Mod.Like.of_iso (Mod.tensorComm .. ≪≫ Mod.isoOfBijective _ (Map.projection_bijective ..) ≪≫
    (Map.pushFunctor _).mapIso (Mod.tensorComm ..))).apply_eq hL (o'.on.mono fun _ => Covering.mem_Z_of_le (into u))).symm

theorem tendsto_cross [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] {l : Filter ℕ} {v : ℕ → P.Mod → ℝ} {c : ℕ → ℝ}
    (hv : ∀ n, IsWeight π.Z (v n)) (t : ∀ y ∈ π.Z, ∀ W : P.Mod, W.Over y → Tendsto (fun n => c n * v n W) l (𝓝 (w W))) (o : V.Over x)
    (φ : (Γ →₀ ℝ) →ₗ[ℝ] M) : Tendsto (fun n => c n • φ (cross π (v n) z x V)) l (𝓝 (φ (cross π w z x V))) := by
  have fin := finOn_tor hx (P.cutMap z.ideal) o
  obtain ⟨r, null⟩ := eventually_atTop.1 fin.null
  have sum {w} (h : IsWeight π.Z w) : cross π w z x V = _ := altSum_eq_sum fun n l => (h.sorted hz hx).1.null (null n l)
  simp only [sum h, sum (hv _), map_sum, map_zsmul, Finset.smul_sum, smul_comm (c _)]
  refine tendsto_finsetSum _ fun i _ => .zsmul ?_ _
  refine (fin.each i).induction (fun W n => ?_) (fun y m g => ?_) fun U W Q o e a b => ?_
  · simp [(h.sorted hz hx).1.null n, ((hv _).sorted hz hx).1.null n, tendsto_const_nhds]
  · have m := (fin.each i).supp m
    have o := y.over.twist g
    simp only [(h.sorted hz hx).2 y m _ o, ((hv _).sorted hz hx).2 y m _ o, map_smul, smul_smul]
    exact (t _ (Covering.mem_Z_of_le hx m) _ (over_push o)).smul_const _
  · simpa only [(h.sorted hz hx).1.ext o e, ((hv _).sorted hz hx).1.ext o e, map_add, smul_add] using a.add b

end IsWeight

omit hx

variable {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ]

theorem IsWeight.isClass (h : IsWeight π.Z w) (φ : (𝒞 → ℝ) →ₗ[ℝ] ℝ) : π.IsClass fun x V A => φ (overlap A (cross π w z x V)) where
  null hx _ n := by ext; simp [h.cross_null hz hx n]
  exact f g hx o i e s := by ext; simp [h.cross_exact hz hx o ⟨i, e, s⟩]
  spec A hx l o := congrArg φ (by simpa only [overlap, mul_smul] using h.cross_spec hz hx o l fun γ A' => 𝒞.mass (A' ⊓ γ • A))
  sup {_ _ A B} _ _ d := by
    rw [← map_add]; congr 1; ext A'
    have (γ : Γ) : 𝒞.mass (A' ⊓ γ • (A ⊔ B)) = 𝒞.mass (A' ⊓ γ • A) + 𝒞.mass (A' ⊓ γ • B) := by
      rw [𝒞.smul_sup, inf_sup_left, 𝒞.mass_sup (((𝒞.disjoint_smul γ).2 d).mono inf_le_right inf_le_right)]
    simp only [overlap, linearCombination_apply, Finsupp.sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, this, smul_add, Finset.sum_add_distrib]

omit hz

theorem IsWeight.isClass_mass (h : IsWeight π.Z w) : π.IsClass fun _ V A => w V * 𝒞.mass A :=
  ⟨fun m o n => by ext; simp [h.null m o n], fun f g m o i e s => by ext; simp [h.exact f g m o i e s, add_mul], by simp,
    fun _ _ d => by rw [𝒞.mass_sup d, mul_add]⟩

theorem IsSmall.overlap_le {φ : (𝒞 → ℝ) →ₗ[ℝ] ℝ} (h : IsSmall φ) (c : Γ →₀ ℝ) (A : 𝒞) : |φ (overlap A c)| ≤ (c.sum fun _ r => |r|) * 𝒞.mass A := by
  simp only [overlap, linearCombination_apply, Finsupp.sum, map_sum, map_smul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun γ _ => ?_)
  rw [smul_eq_mul, abs_mul]; gcongr
  exact h _ _ (fun _ _ d => by rw [inf_sup_right, 𝒞.mass_sup (d.mono inf_le_left inf_le_left)]) fun _ =>
    (abs_of_nonneg (𝒞.mass_nonneg _)).trans_le ((𝒞.mass_mono inf_le_right).trans (𝒞.mass_smul ..).le)

end RamanujanBound.Lift
