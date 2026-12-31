import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.MatrixSequence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.FamilyRegularity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Grand.Limit RamanujanBound Finset Tests.Filtration Products.Lat Products.Lat.Stage
open Summit.Model (block block_apply)
open Order.Ideal (principal principal_le_iff)
variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W E : Stage F} {x y : F.Axis} {g e : Point} {c : ℚ≥0} {𝒟 : Family W} [Fintype κ]

theorem principal_images (v : κ → W.Endo e) : principal (images v) = ⨆ k, principal ((v k).push ⊤) :=
  (apply_sup_eq_sup_comp principal Spans.principal_sup Order.Ideal.principal_bot).trans (sup_univ_eq_iSup _)
theorem exists_start {l : Point} (h : ∀ i, (l + e) i < g i) : ∃ g₀ : Point, (∀ i, l i < g₀ i) ∧ g₀ + e = g :=
  ⟨g - e, fun i => lt_tsub_iff_right.2 (h i), tsub_add_cancel_of_le fun i => le_add_self.trans (h i).le⟩
theorem tame_images (v : κ → W.Endo e) (h : ∀ i, e i < g i) : (images v).IsTame g := by
  obtain ⟨g, p, rfl⟩ := exists_start (l := 0) (e := e) (g := g) (by simpa)
  rw [images, sup_univ_eq_iSup]; exact .iSup (fun k => .push (.top p) _ p) (Point.Pos.add p _)
theorem sits_images (v : κ → W.Endo e) (h : ∀ i, e i < g i) (t) : Sits (g + t) (principal (images v)) (span t (principal (images v))) := by
  obtain ⟨g, p, rfl⟩ := exists_start (l := 0) (e := e) (g := g) (by simpa)
  have top {g : Point} (p : g.Pos) : (⊤ : W.Part).IsTame g := Order.Ideal.principal_top (P := W.Sub) ▸ frequently_principal (.top p)
  simp only [principal_images, span_iSup, ← Endo.map_principal, Order.Ideal.principal_top, ← Endo.map_span, add_right_comm g e]
  exact .iSup_le fun k => Sits.mono (((top (Point.Pos.add p t)).excess_endo_map_le_of_isTame ((top p).span p t) (Point.Pos.add p t) (v k)).trans (sits_top p t)) le_rfl (le_iSup_of_le k le_rfl)
theorem made_images {p : RowRelationData W x} (v : κ → W.Endo e) (op : ∀ k n, p.Op n ((v k).u n)) (h : ∀ i, (p.low + e) i < g i) : p.Made g (principal (images v)) := by
  obtain ⟨g, p, rfl⟩ := exists_start h
  exact principal_images v ▸ .iSup fun k => .image _ p (op k)

variable (K : Rounding x)

variable (E) in
abbrev Shape.self : Shape K (K.on E) 0 :=
  ⟨E.M, row_finite E, fun n _ h => E.isTame.regular n _ (by simpa using h), fun _ => 𝟙 _, fun _ _ => Function.surjective_id, K.rel E, rel_apply K⟩

abbrev Shape.quot {A : E.Sub} (h : A.IsSmooth g) : Shape K (K.on E) g :=
  ⟨fun n => GradedSubmodules.quot (A n), fun n a => inferInstanceAs (Module.Finite (E.Y n).Cᵐᵒᵖ ((GradedSubmodules.quot (A n)).obj a)), h,
    fun n => (powerF _ _ _).map (GradedSubmodules.proj (A n)), fun _ _ => (Submodule.mkQ_surjective _).comp_left, K.rel E ⊔ A.pow _, quot_apply K A⟩

theorem mem_iSup_range {R U V : Type} [Ring R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] (f : κ → U →ₗ[R] V) {v} : v ∈ ⨆ k, (f k).range ↔ ∃ u : κ → U, ∑ k, f k (u k) = v := by
  refine ⟨fun h => ?_, fun ⟨u, e⟩ => e ▸ sum_mem fun k _ => Submodule.mem_iSup_of_mem k ⟨_, rfl⟩⟩
  obtain ⟨u, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := univ) (f · |>.range) v).1 (by simpa)
  exact ⟨(u · |>.2.choose), sum_congr rfl fun k _ => (u k).2.choose_spec⟩

theorem mem_swap (m : Mult ι) {n a b} (e : a + F.deg (x.i.by K.e) n = b) (v : Fin (m.q n) → Fin (K.q n) → (E.M n).obj b) :
    (∀ j ∈ Set.univ, v j ∈ (K.rel E n).1 b) ↔ Function.swap v ∈ ⨆ l, (relMap K (power (E.M n) (Fin (m.q n))) n l a b).range := by
  rw [rel_apply K e, mem_iSup_range]
  refine (forall_congr' fun j => true_imp_iff.trans (mem_iSup_range (relMap K (E.M n) n · a b))).trans (Classical.skolem.trans
    ⟨fun ⟨u, h⟩ => ⟨fun l i j => u j l i, funext₂ fun i j => ?_⟩, fun ⟨u, h⟩ => ⟨fun j l i => u l i j, fun j => funext fun i => ?_⟩⟩)
  exacts [by simpa [relMap] using congr($(h j) i), by simpa [relMap] using congr($h i j)]

variable (E) in
abbrev Shape.swap (m : Mult ι) : Shape K ((K.on E).pow m) 0 :=
  ⟨(E.pow m).M, row_finite (E.pow m),
    fun n _ h => (E.pow m).isTame.regular n _ (by simpa using h), fun _ => ⟨fun _ => ModuleCat.ofHom ⟨⟨Function.swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩,
    fun _ _ v => ⟨Function.swap v, rfl⟩, (K.rel E).pow m, fun {n a b} e => Submodule.ext (mem_swap K m e)⟩

variable {K} in
abbrev Shape.plan (s : Shape K W 0) (K₀ : ℝ) (p : 0 < c) (tame : ∀ {g : Point}, (∀ i, x.i.by K.e i < g i) → s.rel.IsTame g) : RowRelationData W x where
  K := K₀
  c := c
  low := 0 + x.i.by K.ℓ
  rel := s.rel
  Op n := Descends (s.map n)
  central n t z := ⟨.central _ t z, fun _ => hom_act (s.map n) z.1⟩
  tame h := tame fun i => (le_add_left (K.by_le i)).trans_lt (h i)
  deg := scaled x c
  deg_eq := scaled_eq p
  spanning n t pos := by
    have := divides_units (W.Y n) (x.greatest t n)
    rw [← scaled_eq p] at this ⊢
    convert! spanning_of_divides (F.convex_deg _ n) (by positivity) this using 3 with j
    exact Subtype.ext (by simp [vertex, form, Lat.unit, Poly.monomial, Pi.single_apply, apply_ite, ite_smul])

theorem mem_of_axes {Y : X.Over} {M : Y.Mod H} {Z : GradedSubmodules M} {a b c h : Deg H} {z : Fin (d + 1) → _} (div : Divides Y z h (d • h)) (cv : IsConvex h.1)
    (good : ∀ ⦃a⦄, IsConvex (a - c).1 → (Y.all.axes H).Good (GradedSubmodules.quot Z) a) (high : IsConvex (a - c).1) (e : a + h = b) {v} (m : ∀ j, M.act a b (Y.all.cen h (z j)) v ∈ Z.1 b) : v ∈ Z.1 a := by
  let y : Coords (Y.all.deg H) ⊤ d := ⟨h, (Y.all.cen h <| z ·), trivial, fun _ => of_mem ..⟩
  have : y.ExactAt (GradedSubmodules.quot Z) a := Whole.exact_of_noZero (Δ := {a | IsConvex (a - c).1}) y.mem (Divides.noZero (δ := d • h) div) (fun a c k => by
    simp only [Set.mem_ofPred, add_sub_right_comm]; exact ⟨Divisors.add_mem c ((convex P).Convex.nsmul_mem cv k), Divisors.add_mem c (nsmul_mem H.2 k)⟩) good high
  subst e; exact (Submodule.Quotient.mk_eq_zero _).1 (this.injective rfl fun j => (Submodule.Quotient.mk_eq_zero _).2 (m j))

theorem sits_of_le {N A : W.Sub} (l : ∀ n, (N n).1 (F.deg g n) ≤ (A n).1 _) : Sits g (principal N) (principal A) :=
  le_of_tendsto' (tendsto_excess₂ g N A) fun n => by rw [term_eq, relLength_eq_zero_of_le (l n), zero_div]

theorem slopes {Z : W.Sub} (smooth : Z.IsSmooth 𝒟.low) (le : 𝒟.base ≤ Z) (null : ∀ {g}, 𝒟.Has g → F.Null (term (F.deg g) Z 𝒟.base)) (big : x.i.by d ≤ 𝒟.low) :
    𝒟.Slopes x := fun g I h => by
  choose z div using fun n => exists_divides (W.Y n) (F.convex_deg (x.i.by 1) n)
  let s (j) : W.Scalar (x.i.by 1) := ⟨(z · j), (div · |>.mem j)⟩
  have high {e : Point} (l : e ≤ 𝒟.low) (n) : IsConvex (F.deg g n - F.deg e n).1 := by
    simpa using F.convex_sub (s := 1) (t := 1) (fun i => by simpa using (l i).trans (h.has i).le) n
  have sum {f : Fin (d + 1) → ℝ} {a} (l : ∀ j, f j ≤ a) : ∑ j, f j ≤ (d + 1) * a := by simpa using sum_le_sum (s := univ) fun j _ => l j
  constructor
  · have one : univ.inf (fun j => (s j).endo.comap 𝒟.bot) ≤ principal (⨅ j, (s j).endo.pull 𝒟.base) := fun N m => Order.Ideal.mem_principal.2 <|
      le_iInf fun j => ((inf_le (f := fun j => (s j).endo.comap 𝒟.bot) (mem_univ j)).trans_eq ((s j).endo.comap_principal 𝒟.base)) m
    have two := sits_of_le (g := g) (N := ⨅ j, (s j).endo.pull 𝒟.base) (A := Z) fun n v m =>
      mem_of_axes (div n) (F.convex_deg ..) (smooth n) (high le_rfl n) rfl fun j => le n _ (iInf_le (fun j => (s j).endo.pull 𝒟.base) j n _ m)
    have := (two.mono one le_rfl).trans (tendsto_nhds_unique (tendsto_excess₂ g Z 𝒟.base) (null h.has)).le
    refine ((Sits.of_le le_rfl).excess_le_excess₂ this).trans ((excess_finsetInf_le_sum₂ ..).trans (sum fun j => ?_))
    rw [← Scalar.scalar_excess_map_eq_comap]; exact excess_mono₂ ((map_le_span ..).trans le_sup_left) le_rfl _
  have := sits_of_le (g := g + x.i.by 1) (N := ⊤) (A := images (s · |>.endo)) fun n => by
    have e := (F.deg_add g (x.i.by 1) n).symm
    have := Divides.spans (M := W.M n) (f := F.deg (x.i.by 1) n) (δ := d • F.deg (x.i.by 1) n) (a := F.deg g n) (div n) (W.isTame.regular n)
      (by simpa [F.deg_by, Nat.cast_smul_eq_nsmul] using high big n) (F.convex_deg ..) e
    rw [images_apply (s · |>.endo) (a := F.deg g n) fun _ => e]; exact this.ge
  rw [principal_images, ← sup_univ_eq_iSup, Order.Ideal.principal_top] at this
  refine (this.excess_le_excess₂ (.of_le le_rfl)).trans ((excess_finsetSup_le_sum₂ ..).trans (sum fun j => ?_))
  rw [← Endo.map_principal, Order.Ideal.principal_top]; exact (excess_mono₂ le_rfl ((map_le_span (s j) I).trans le_sup_left) _).trans (Scalar.excess_scalar_map_le ..)

end FormsAsCovers.Summit.Products.Spans
