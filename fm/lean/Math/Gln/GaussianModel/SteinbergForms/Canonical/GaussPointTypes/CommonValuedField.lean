import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.GenericScalars
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open Maass.Adic (Scalars)
open Prevaluation.OfValued (pol_le)

variable {F K : Lin} [Tensor F] [Tensor K] {ι κ I J : Type} [Finite ι] [Finite κ] {s θ : ℝ}

def mapScalar (x : SitedFieldEmbedding F K) : Scalars F →+* Scalars K :=
  Scalars.lift (.mk' ⟨⟨fun z => x.onMap z.val, by simp⟩, by simp⟩ (by simp)) fun z => show On ∅ (x.onMap z.val).graph by rw [← Hom.map_graph]; exact x.on z.on_val

theorem val_mapScalar (x : SitedFieldEmbedding F K) (z) : (mapScalar x z).val = x.onMap z.val := rfl

theorem exists_scalar {G : F.Sub (Unit ⊕ Unit)} (o : On ∅ G) (a : G.map .fst = ⊤) (b : G.comap .inr = ⊥) : ∃ z : Scalars F, z.val.graph = G := by
  obtain ⟨f, rfl⟩ : ∃ f : F.Map Unit Unit, f.graph = G := ⟨.ofGraph G a b, by simp⟩
  exact ⟨(⟨f, o⟩ : (On (L := F) ∅).subring Unit), rfl⟩

variable [ValuedField K]

open Lin.Sub Maass.Reduction.ValuationRanks.Valuations in
theorem exists_prevaluation [Complete F] (x : SitedFieldEmbedding F K) {k : SubField F} (rich : k.Rich) (old : ⊤ ≤ old k) (neutral : Hall.Neutral k x) {z : ℝ → Scalars F}
    (ord : ∀ s, Order (mapScalar x (z s)) s) : ∃ v : Prevaluation F, v.const = k ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) X, ∀ θ > 0, v.test θ f X = test θ f (x X) := by
  have int {w : Scalars F} {s} (h : Order (mapScalar x w) s) (e : s = 0) : pol (red.comp x.toPoint).toSpec w.val ≤ 0 := by
    have := pol_le (a := (mapScalar x w).val) fun y m => by simpa [val_apply, e] using h.2.2 m
    rw [pol_eq, val_mapScalar, ← Hom.map_graph] at this
    rwa [pol_eq]
  let v : Prevaluation F := ⟨K.Res, red.comp x.toPoint, k, ⟨rich, fun _ => old trivial, fun _ _ X Y a b => by
      show _ ≤ rk (red (x X) ⊔ red (x Y)); rw [← neutral a b, ← Hom.map_sup, red.rk_eq, x.rk_eq]⟩, z, fun s e => (ord s).1 (by simp [e]),
    fun s t => int (by simpa using ((ord s).mul (ord t)).div (ord (s + t))) rfl, fun s t => int (by simpa using (ord (s + t)).div ((ord s).mul (ord t))) rfl, fun {s} p => by
      have : (red (x (z s).val.graph)).map .snd = ⊥ := by
        rw [Hom.map_graph, ← val_mapScalar, ← fib_lat, ← fib_map _ (lat_le_ball _), lat, Hom.map_graph, ← ball_prod]
        exact fib_eq_bot (map_le_iff.2 fun y m => by simpa [← val_apply, Lin.Map.mem_graph.1 m.1] using (ord s).2.2 (mem_prod.1 m.2).1) p
      exact .of_le fun u w r => (mem_bot.1 (this.le (mem_map_snd.2 ⟨u, r⟩))).symm⟩
  refine ⟨v, rfl, fun {ι κ} _ _ f X θ p => ?_⟩
  let G (s) := (x X).comap .fst ⊓ ((mapScalar x (z s))⁻¹ • Lin.Map.ofMat f : K.Map ι κ).graph
  have count (s) : v.count s f X = rk (poles red.toSpec (G s)) := by
    have : G s = x (X.comap .fst ⊓ ((z s)⁻¹ • Lin.Map.ofMat f : F.Map ι κ).graph) := by
      rw [Hom.map_inf, Hom.map_graph, smul_def, Hom.onMap_comp, onMap_diag, ← val_mapScalar]; simp [G, smul_def]
    rw [this]; rfl
  have map_snd (s d : ℝ) : (sub (G s) ⊓ (ball d : K.Mod ι).prod (ball 0 : K.Mod κ)).map .snd = twist (d - s) ((lat (x X)).map f) ⊓ ball 0 := by
    have b : twist s (twist (d - s) ((lat (x X)).map f)) = (sub (x X) ⊓ ball d).map f := by rw [twist_twist, Hom.map_map, twist_lat]; simp
    ext y
    rw [Lin.Sub.mem_inf, ← (ord s).2 (Y := twist _ _), b, mem_map_snd, Lin.Sub.mem_map, Hom.map_inf, Hom.map_graph, Hom.map_comap]
    simp [-ball_prod, Lin.Sub.Rel, Lin.Map.mem_graph, Types.smul_apply, inv_smul_eq_iff₀ (ord s).1]
    grind
  have le (s) : v.count s f X ≤ rk (lead s ((lat (x X)).map f)) := by
    have e := congrArg (fun Y => fib Y) (map_snd s 0)
    rw [ball_prod, fib_map _ inf_le_right, fib_inf_ball, fib_inf_ball, fib_sub, zero_sub] at e
    rw [lead, ← e, count]
    exact rk_mono (α := K.Res.Sub κ) fun y m => mem_map_snd.2 ⟨0, mem_poles.1 m⟩
  have ge {t s} (h : t < s) : rk (lead t ((lat (x X)).map f)) ≤ v.count s f X := by
    have p := sub_pos.2 h
    have e := congrArg (fun Y => fib Y) (map_snd s (s - t))
    rw [fib_map _ (inf_le_right.trans (by rw [← ball_prod]; gcongr)), fib_inf_ball, sub_sub_cancel_left] at e
    rw [lead, ← e, count]
    refine rk_mono (α := K.Res.Sub κ) fun y m => ?_
    obtain ⟨u, r⟩ := mem_map_snd.1 m
    obtain ⟨a, b⟩ := Lin.Sub.mem_inf.1 (fib.inf_le _ _ r)
    rw [fib_sub] at a
    obtain rfl : u = 0 := by simpa [fib_ball p] using b
    exact mem_poles.2 a
  have m := monotone_rk_lead ((lat (x X)).map f)
  rw [ValuedField.test, len_ball (map_le_ball f (lat_le_ball _)) p.le, Prevaluation.test,
    intervalIntegral.integral_comp_mul_right (fun s => v.count s f X) p.ne', zero_mul, one_mul, smul_eq_mul, inv_mul_eq_div]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [m.countable_not_continuousAt.ae_notMem MeasureTheory.volume] with s c _
  exact (le s).antisymm (le_of_tendsto ((not_not.1 c).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio s))) (eventually_nhdsWithin_of_forall fun _ => ge))

theorem exists_subfield {E : Lin} [Tensor E] [Complete E] {K : I → Lin} [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] {e : ∀ p, SitedFieldEmbedding E (K p)} {Z} (o : I)
    (agree : Agree (Made e Z)) (all : ∀ s : ℝ, ∃ z ∈ Z, ∀ p, Order (z p) |s|) {k : SubField E} (rich : k.Rich) (old : ⊤ ≤ old k) :
    ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (j : SitedFieldEmbedding E F) (x : ∀ p, SitedFieldEmbedding F (K p)), (∀ p, (x p).comp j = e p) ∧ ⊤ ≤ Maass.old (k.image j) ∧
      (∀ s, ∃ z, Order (mapScalar (x o) z) s) ∧ ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) X, ∀ θ > 0, ∀ p, test θ f (x p X) = test θ f (x o X) := by
  have cl := closed_made e Z
  let A (p) (z : Z) := (z.1 p).val.graph
  have type (p) : SameType ((e o).transfer (e p)) (A o) (A p) := fun α _ π g _ m => by
    obtain ⟨X, rfl⟩ := (e o).range_apply.1 m
    have made : Made e Z fun p => blockOf (A p) π g := by
      convert (cl.pi fun a => cl.perm (π a) (.gen (g a).2)).comap (.pull (Equiv.sigmaEquivProd α _).symm) using 2
      ext; simp [blockOf, A]
    have one {L : Lin} {ι : Type} [Finite ι] (Y : L.Sub ι) : Y.map (1 : Mat ι ι) = Y := by ext; simp
    simpa [test, one, len_lat_ball] using agree (1 : Mat (Σ _ : α, Unit ⊕ Unit) (Σ _ : α, Unit ⊕ Unit)) (made.inf (.const X)) 1 one_pos p o
  choose σ const gen using fun p => (type p).exists_emb
  generalize eN : (e o).range.adjoin (A o) = N at σ const gen
  obtain ⟨j, ej⟩ := N.incl.exists_lift (e o) fun _ _ X => by simpa [← eN] using (e o).range.le_adjoin (A o) ((e o).range_self X)
  have ex (z : Z) : ∃ w : Scalars N.lin, N.incl w.val.graph = A o z := by
    obtain ⟨G, h⟩ := N.incl.range_apply.1 (by simp [← eN] : N.incl.range (A o z))
    obtain ⟨w, rfl⟩ := exists_scalar (G := G) (N.incl.on_iff.1 (h ▸ (z.1 o).on_val)) (N.incl.eq_iff.1 (by simp [h, A])) (N.incl.eq_iff.1 (by simp [h, A]))
    exact ⟨w, h⟩
  choose w ew using ex
  let x (p) := (σ p).after N.incl fun _ _ => N.incl_mem
  have xj (p) {ι : Type} [Finite ι] (X : E.Sub ι) : x p (j X) = e p X := (congrArg _ (ej X)).trans ((const p _ ((e o).range_self X)).trans (by simp))
  have xw (p z) : x p (w z).val.graph = A p z := (congrArg _ (ew z)).trans (gen p z)
  clear_value x
  have top {ι : Type} [Finite ι] (X : N.lin.Sub ι) : j.range.adjoin (w · |>.val.graph) X := by
    obtain ⟨Y, m, h⟩ := (eN.ge.trans (SubField.adjoin_le.2 ⟨(e o).range_le.2 fun _ _ X => ⟨_, j.range.le_adjoin _ (j.range_self X), ej X⟩,
      fun z => ⟨_, j.range.adjoin_self (w · |>.val.graph) z, ew z⟩⟩) : N ≤ (j.range.adjoin (w · |>.val.graph)).image N.incl) (N.incl_mem X)
    exact N.incl.eq_iff.1 h ▸ m
  refine ⟨_, _, inferInstance, j, x, fun p => SitedFieldEmbedding.ext fun _ _ => xj p, fun _ _ X _ => ?_, fun s => ?_, fun f X θ θ0 p => eq_of_forall_dist_le fun ε z => ?_⟩
  · exact SubField.adjoin_le.2 ⟨j.range_le.2 fun _ _ _ => (rich.exchangeable_image_iff j).2 (old trivial), fun z => Maass.exchangeable_of_dist_turn_perm_lt (k := k.image j) fun g ε p =>
      let ⟨Θ, q, m⟩ := (rich.image j).packings Unit
      ⟨Θ, m, by rwa [← turnEmb_apply q, turnEmb_of_indep q (On.indep (w z).on_val (on_univ Θ) (by simp)), perm_scalar, dist_self]⟩⟩ (top X)
  · obtain ⟨⟨a, u, h⟩, b, v, k⟩ := And.intro (all (|s| + s)) (all s)
    have e (z) : mapScalar (x o) (w z) = z.1 o := Scalars.val_injective (Lin.Map.graph_injective ((Hom.map_graph _).symm.trans (xw o z)))
    exact ⟨w ⟨a, u⟩ / w ⟨b, v⟩, by simpa [e, abs_of_nonneg (show 0 ≤ |s| + s by linarith [neg_le_abs s])] using (h o).div (k o)⟩
  obtain ⟨n, π, g, _, m, d⟩ := SubField.exists_expr_pi (top X) (half_pos z)
  obtain ⟨R, rfl⟩ := j.range_apply.1 m
  have made : Made e Z fun p => x p ((j R).relImage (.pi fun a => perm (π a) (w (g a)).val.graph)) := by
    convert ((Made.const R).inf ((cl.pi fun a => .gen (g a).2).comap .fst)).map .snd using 2
    simp only [Hom.map_relImage, Lax.map_pi, perm_scalar, xj, xw]; exact Lin.Sub.ext fun _ => Lin.Sub.mem_relImage.trans mem_pack.symm
  have near (p) := abs_le.1 ((abs_test_sub_le f _ _ θ0).trans ((distMod_le_dist _ _ θ0).trans (((x p).dist_eq ..).trans_le d.le)))
  have := agree f made θ θ0 p o
  exact abs_le.2 ⟨by linarith [near p, near o], by linarith [near p, near o]⟩

theorem exists_common {E : Lin} [Tensor E] [Complete E] [Countable I] {K : I → Lin} [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] {e : ∀ p, SitedFieldEmbedding E (K p)} {o : I}
    (agree : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) X, ∀ θ > 0, ∀ p q, test θ f (e p X) = test θ f (e q X)) (spread : ∀ p, Spread (Big E) (K p))
    (small : ∀ δ > 0, ∃ (κ : Type) (_ : Finite κ) (f : Mat κ Unit) (X : _), ∃ a > 0, rk (lead a ((lat (e o X)).map f)) < rk (lead δ ((lat (e o X)).map f)))
    {k : SubField E} (rich : k.Rich) (old : ⊤ ≤ old k) (neutral : Hall.Neutral k (e o)) {𝒱 : Ultrafilter ℕ} [Unbounded (𝒱 : Filter ℕ)] (V : ∀ p, ValuedPow 𝒱 1 (K p)) :
    ∃ (F : Lin) (_ : Tensor F) (_ : ValuedField F) (j : SitedFieldEmbedding E F) (x : ∀ p, SitedFieldEmbedding F (V p).K), k.image j ≤ Data.const ∧
      ∀ p, IsScalingEmbedding (x p) 1 ∧ (x p).comp j = ((V p).diag one_pos).comp (e p) := by
  obtain ⟨Z, h, all⟩ := exists_scalars agree (fun _ h => pure_of_small e .const h small) spread
  obtain ⟨F, _, _, j, x, comm, old, ord, same⟩ := exists_subfield o h all rich old
  choose z ord using ord
  obtain ⟨v, ev, tests⟩ := exists_prevaluation (x o) (rich.image j) old (by rintro _ _ _ _ ⟨X, a, rfl⟩ ⟨Y, b, rfl⟩; exact (comm o ▸ neutral) a b) ord
  obtain ⟨A, -, const⟩ := ValuedLimit.exists_of_prevaluations 𝒱 _ (θ := fun _ => 1) (fun _ => v) (by simp)
  have ex (p) : ∃ σ : SitedFieldEmbedding A.K (V p).K, IsScalingEmbedding σ 1 ∧ ∀ {ι : Type} [Finite ι] (X : ℕ → F.Sub ι), σ (A.lim X) = (V p).lim (x p <| X ·) := by
    have eq {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) {θ} (z : 0 < θ) : test θ f ((V p).point ((x p).upow 𝒱 X)) = test θ f (A.point X) := by
      obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
      simpa using tendsto_nhds_unique ((V p).tendsto_test f (x p <| X ·) z) ((A.tendsto_test f X z).congr fun i => by simp [Tests.of, tests _ _ _ z, same _ _ _ z p])
    have rank {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) := tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop f _) (tendsto_test_atTop f _)
      ((eventually_gt_atTop 0).mono fun _ => eq f X)
    obtain ⟨y, h⟩ := exists_point_factor A.point ((V p).point.comp ((x p).upow 𝒱).toPoint) A.surjective fun _ _ _ _ f X => (rank f X).le
    refine ⟨y.toSitedFieldEmbedding fun _ _ X Y => ?_, ⟨one_pos, fun f X z => ?_⟩, fun X => (h _).trans (by simp [ValuedLimit.lim])⟩
    · obtain ⟨Z, e⟩ := A.surjective (X.prod Y)
      have := rank (.fst + .snd) Z
      rw [← show y (A.point Z) = (V p).point ((x p).upow 𝒱 Z) from h Z, e] at this
      simpa [← Lin.Sub.sup_eq_map] using this.ge
    · obtain ⟨X, rfl⟩ := A.surjective X
      rw [mul_one]; exact (congrArg _ (h X)).trans (eq f X z)
  choose σ scales lim using ex
  have diag (p) {ι : Type} [Finite ι] (X : E.Sub ι) : σ p (A.lim fun _ => j X) = (V p).diag one_pos (e p X) := by rw [lim, ← comm]; rfl
  obtain ⟨i, h⟩ := (σ o).exists_lift (((V o).diag one_pos).comp (e o)) fun _ _ X => (SitedFieldEmbedding.range_apply _).2 ⟨_, diag o X⟩
  replace h {ι : Type} [Finite ι] (X : E.Sub ι) := (σ o).eq_iff.1 ((h X).trans (diag o X).symm)
  refine ⟨_, _, _, i, σ, ?_, fun p => ⟨scales p, SitedFieldEmbedding.ext fun _ _ X => (congrArg _ (h X)).trans (diag p X)⟩⟩
  rintro _ _ _ ⟨X, m, rfl⟩
  exact (const _).2 ⟨fun _ => j X, inferInstance, fun _ => ev.ge ⟨X, m, rfl⟩, by rw [h]⟩

section
variable [Countable I] {𝒰 : Ultrafilter I} {𝒱 : Ultrafilter ℕ} {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)] {M : I → ℝ} (V : ValuedProd 𝒰 Ω M)
  (W : ValuedPow 𝒱 1 V.K)

def againPoint : Galois.Point (FieldUltraproduct (uiter 𝒱 fun _ => 𝒰) (Ω ·.2)) W.K :=
  W.point.comp ((Point.uprod 𝒱 fun _ => V.point).comp (FieldUltraproduct.iterate 𝒱 (fun _ => 𝒰) fun _ => Ω).toPoint)

theorem again_lim (X : ∀ p : ℕ × I, (Ω p.2).Sub ι) : againPoint V W (ulim _ X) = W.lim fun m => V.lim fun i => X (m, i) := by simp [againPoint, ValuedLimit.lim]

@[reducible] def again : ValuedProd (uiter 𝒱 fun _ => 𝒰) (Ω ·.2) (M ·.2) where
  K := W.K
  point := againPoint V W
  surjective Y := by
    obtain ⟨X, _, rfl⟩ := W.exists_lim Y
    choose Z _ e using fun m => V.exists_lim (X m)
    exact ⟨_, (again_lim V W fun p => Z p.1 p.2).trans (by simp only [e])⟩
  tendsto_test f X _ θ p := tendsto_nhds.2 fun U o m => eventually_uiter.2 <| by
    rw [again_lim] at m
    exact ((W.tendsto_test f _ p).eventually (o.mem_nhds m)).mono fun k m => V.tendsto_test f (fun i => X (k, i)) p (o.mem_nhds (by rwa [mul_one] at m))

end

end SteinbergForms.Canonical.Types
