import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.StretchedReading
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.WidthPullback
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.CountableGauge

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Twigs SteinbergForms.Sections Filling Lin.Sub Finset
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)
open Cover.Lengths (Reads value sections)
open Maass.Reduction.ValuationRanks.Valuations (diag_apply diag_mem)
open Lin.Map (mem_image image_le_iff)
set_option linter.unusedSectionVars false

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [Finite ι] [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} {U W : Set Site}
  {T N : SteinbergForms.Frame Ω G P} {ψ : Cell G} {w r η : ℝ}

local notation "dg" => Reduction.ValuationRanks.Valuations.diag _

variable (v T ψ U) in
structure Row (k : ℕ) where
  R : ℕ
  e : Fin R → Fn v
  y : Fin k → Fn v
  Γ : Ω.Sub Unit
  mem : T ∈ v.frames
  fits : S.Fits T ψ
  size : R * (T.unit * ψ.area) ≤ 1
  ker : ∀ z ∈ T.space.pow _, ∑ q, (e q).1 (z q) = 0 ↔ z ∈ (T.K v.pt ψ).pow _
  sum (l) : ∃ ξ : Fin R → Op Ω, (∀ q, v.const (ξ q).graph ∧ (ξ q).range ≤ T.space) ∧ ∑ q, (e q).1 * ξ q = (y l).1
  const : v.const Γ ∧ Γ ≤ T.space
  spans (q) {p : Op Ω} : v.const p.graph → p.range ≤ Γ → ∃ c : Fin k → Op Ω, (∀ l, v.const (c l).graph) ∧ ∑ l, (y l).1 * c l = (e q).1 * p
  on : T.sites ⊆ U ∧ On U Γ ∧ (∀ q, On U (e q).1.graph) ∧ ∀ l, On U (y l).1.graph

theorem Row.exists_left {k} (A : Row v U T ψ k) {p : Op Ω} (ρ : Fn v) (m : v.field p.graph) (l : p.range ≤ T.space) (kills : T.K v.pt ψ ≤ ρ.1.ker) :
    ∃ s : Fin A.R → Fn v, ∀ a b, (s a).1 * ((A.e b).1 * p) = if a = b then ρ.1 * p else 0 := by
  obtain ⟨g, mg, h⟩ := Twigs.exists_section (f := mat (row fun q => (A.e q).1 * p)) v.rich_field (hasMap_mat fun _ q => op_mul (A.e q).2 m)
  obtain ⟨g, rfl, each⟩ := exists_mat mg
  refine ⟨fun a => ⟨ρ.1 * p * g a (), op_mul (op_mul ρ.2 m) (each a ())⟩, fun a b => DFunLike.ext _ _ fun x => ?_⟩
  have e := congrFun (h (fun _ => (A.e b).1 (p x)) (mem_image.2 ⟨Pi.single b x, mem_top, funext fun _ => mat_single ..⟩)) ()
  have := kills (mem_pow.1 ((A.ker (fun q => p (g q () ((A.e b).1 (p x)) - if q = b then x else 0)) (mem_pow.2 fun _ => l (Op.mem_range.2 ⟨_, rfl⟩))).1
    (by simp only [map_sub, sum_sub_distrib]; simpa [apply_ite p, apply_ite (A.e _).1, sub_eq_zero] using e)) a)
  split <;> simp_all [sub_eq_zero]

theorem exists_idem_off {k : SubField Ω} {A : Ω.Sub Unit} (r : k.Rich) (h : k A) (o : On W A) (u : U.Countable) (c : W.Countable) (d : Disjoint U W) :
    ∃ π : Op Ω, k π.graph ∧ On Uᶜ π.graph ∧ π * π = π ∧ π.range = A := by
  obtain ⟨π, m, e, rfl⟩ := exists_idem r h
  obtain ⟨g, fix, -, off⟩ := Twigs.exists_move (x := Empty.elim) u c d nofun fun _ : Unit => π
  exact ⟨g • π, by simpa, off (), by rw [← smul_mul', e], by simpa using On.fixed o fix⟩

theorem range_le_ker {π : Op Ω} (e : π * π = π) : π.range ≤ (1 - π).ker := fun _ m => by
  obtain ⟨x, h⟩ := Op.mem_range.1 m
  simpa [← h, sub_eq_zero] using congr($e.symm x)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Φ : Width →L[ℝ] Width} {D E F : Filling.Divisor n}

variable (Y) in
def Val (f : Y.Pt → K.Map Unit Unit) (φ : K.Map Unit Unit) : Prop := Reads Y (f · |>.graph) φ.graph

namespace Val
variable {f g : Y.Pt → K.Map Unit Unit} {φ χ : K.Map Unit Unit}

theorem form {a} (m : a ∈ Y.forms D) (o : Off Y.sites a) : Val Y (Bop.val <| a ·) (Bop.val (Y.gauss.value a)) := by
  have e (c : Bop K) : Cover.ratio 1 c = (Bop.val c).graph := Lin.Sub.rel_ext (by simp [Cover.ratio, Lin.Sub.Rel, Sum.elim_eq_iff, ← Lin.Map.rel_graph])
  simpa only [Y.gauss.value_one, Pi.one_apply, e] using! Reads.ratio (Y := Y) (c := 1) (f := a) (one_mem _) ⟨⟨_, m⟩, o⟩

theorem mul (a : Val Y f φ) (b : Val Y g χ) : Val Y (f * g) (φ * χ) := by
  have e (f g : K.Map Unit Unit) : (f * g).graph = _ := Lin.Map.graph_comp ..
  simp only [Val, Pi.mul_apply, e]; exact ((Reads.comap b _).inf ((Reads.comap a _).comap _)).map _

theorem range (a : Val Y f φ) : Reads Y (f · |>.range) φ.range := Reads.relImage a .top

theorem excess_jets₂ {A B} (a : Reads Y A (B : K.Sub Unit)) (E) : exc (Y.gauss.jets E) (B.pow _) = rk (Y.frame E) * Y.gauss.mean fun y => exc ⊤ (A y) := by
  have k {A B} (a : Reads Y A (B : K.Sub Unit)) : rk (Y.gauss.jets E ⊓ B.pow _) = rk (Y.frame E) * rk B := by
    rw [← a.rk_jets, ← rk_reindex (.punitProd _) (B.tens _)]; congr 1; ext; simp [mem_tens, and_comm]
  have := k (.top (Y := Y))
  rw [pow_top, inf_top_eq] at this
  rw [← Reads.top.excess_eq_gauss_mean a, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ le_top, k a, this, mul_sub]

theorem rk_sub (a : Val Y f φ) (b : Val Y g χ) (E) : rk ((dg (φ - χ)).image (Y.gauss.jets E)) = rk (Y.frame E) * Y.gauss.mean fun y => rk (f y - g y).range := by
  have e (f g : K.Map Unit Unit) : (f - g).ker = (f.graph ⊓ g.graph).relSymm.relImage ⊤ := by ext; simpa [sub_eq_zero] using eq_comm
  have : Reads Y (fun y => (f y - g y).ker) (φ - χ).ker := by simp only [e]; exact ((Reads.inf a b).comap _).relImage .top
  simp only [fun y => Lin.Map.rk_image (f y - g y) ⊤, Lin.Map.rk_image _ (Y.gauss.jets E)]
  rw [← excess_jets₂ this, ← Sections.preimage_pow, pow_bot]

theorem stable (a : Val Y f φ) (E) : (dg φ).image (Y.gauss.jets E) ≤ Y.gauss.jets E := image_le_iff.2 fun x m => by
  obtain ⟨z, h, e⟩ := mem_image.1 ((Reads.map_jets (E := E) a .fst).ge (show (fun p : Unit × _ => x p.2) ∈ _ from
    mem_tens.2 ⟨fun k => mem_map.2 ⟨Sum.elim (fun _ => x k) (φ fun _ => x k), φ.rel_graph.2 rfl, by simp⟩, fun _ => m⟩))
  obtain rfl : (fun k => z (.inl (), k)) = x := funext fun k => by simpa using congrFun e ((), k)
  rw [mem_tens] at h
  refine Lin.Map.mem_preimage.2 ?_
  convert h.2 (.inr ()) using 1; ext k
  rw [diag_apply]; exact congrFun (φ.rel_graph.1 (show Sum.elim (fun _ => z (.inl (), k)) (fun _ => z (.inr (), k)) ∈ φ.graph by convert h.1 k with (_ | _) <;> rfl)) ()

end Val

theorem reads_stretch {A B} (h : Reads Y A (B : K.Sub ι)) (p : 0 < r) : Reads (Y.stretch p) A B := fun ε e =>
  have m {a} (h : a ∈ HodgeMetricFramesVote.all Y Y.sites) : a ∈ HodgeMetricFramesVote.all (Y.stretch p) Y.sites := ⟨let ⟨D, m⟩ := h.1; ⟨r⁻¹ • D, by simpa [p.ne']⟩, h.2⟩
  let ⟨Φ, k⟩ := h ε e; ⟨⟨Φ.κ, Φ.μ, Φ.f, Φ.h, fun _ _ => m (Φ.f_mem ..), fun _ _ => m (Φ.h_mem ..)⟩, k⟩

theorem point_const (C : Covering v Y) {A : Ω.Sub ι} (m : v.const A) (y) : point C y A = C.hom.emb A :=
  (congrArg (C.φ.emb y ·) (onField_const _ m)).trans (C.φ.emb_const y (C.hom.const m))

theorem point_K (C : Covering v Y) (m : T ∈ v.frames) (y) : point C y (T.K v.pt ψ) = (C.hom.frame T).K (C.φ.pt y) ψ :=
  (congrArg (C.φ.emb y ·) (onField_K _ m _)).trans (C.φ.emb_K (C.φ.generic y) (C.hom.mem m) _)

theorem sections_stretch {A B} (h : Reads Y A B) (p : 0 < r) : sections (Y.stretch p) D A = sections Y (r • D) A := by
  rw [sections, sections, (reads_stretch h p).value_eq, h.value_eq]
  exact congrArg (Y.frame (r • D) ⊓ ·) ((MulAction.surjective₀ (α := Filling.Divisor n) p.ne').iInf_comp fun F => (Y.gauss.jet (r • D) F).preimage (B.pow _))

theorem excess_le_coverMixed {C : Covering v Y} (h : C.Pulls Φ) {Γ} (mN : N ∈ v.frames) (mT : T ∈ v.frames) (fN : S.Fits N ψ) (fT : S.Fits T ψ) (c : v.const Γ) (o : On U Γ) (sub : T.sites ⊆ U)
    (u : U.Countable) (d : Disjoint Y.sites U) (d' : Disjoint N.sites (Y.sites ∪ U)) (e : deg D = Φ N.width) :
    exc (N.space ⊓ Γ) (N.D T ψ) * (rk (Y.frame D) / rk N.space) ≤ exc (Y.frame D ⊓ (C.hom.emb Γ).pow _) (Cover.mixed Y C.φ.pt D (C.hom.frame T) ψ) := by
  obtain ⟨F, inv⟩ := h.framed
  have apart := d'.mono_right (sub.trans Set.subset_union_right)
  replace o := C.hom.emb.on c o
  rw [← C.hom.sites_eq mT] at sub; rw [← C.hom.sites_eq mN] at d'
  refine le_of_forall_pos_le_add fun ε q => ?_
  obtain ⟨f, k, near⟩ := F.near_mixed (D := D) (M := C.hom.frame N) (ψ := ψ) 1 (fun k => e ▸ F.pull_pos inv N.width_pos k) u d d' (by rw [e, inv, C.hom.width_eq mN]; exact one_mul _) sub
    (F.algebraic (C.fits mT fT).mem) (C.fits mN fN) ⟨C.V.subset_full (C.fits mT fT).mem, (C.fits mT fT).small, (C.fits mT fT).wide⟩ ε q
  rw [show ψ.about 1 = ψ by simp] at near
  replace near := (excess_triangle₄ (Y.frame D ⊓ (C.hom.emb Γ).pow _) _ _).trans (add_le_add_right ((excess_le_dist₂ _ _).trans ((dist_comm _ _).trans_le near)) _)
  refine le_of_eq_of_le ?_ near
  have x : On (U ∪ (C.hom.frame N).sites) ((C.hom.frame N).space ⊓ C.hom.emb Γ) := Class.inf _ (On.inr (SteinbergForms.Frame.on_space _)) (On.inl o)
  have y : On (U ∪ (C.hom.frame N).sites) ((C.hom.frame N).D (C.hom.frame T) ψ) := On.mono (SteinbergForms.Frame.on_D _ _ _) (Set.union_subset Set.subset_union_right (sub.trans Set.subset_union_left))
  have z : Y.frame D ⊓ (C.hom.emb Γ).pow _ = f ((C.hom.frame N).space ⊓ C.hom.emb Γ) := by rw [k.inf_pow o, k.space]
  have w : C.hom.emb (N.D T ψ) = (C.hom.frame N).D (C.hom.frame T) ψ := by simpa using C.hom.map_D mN mT apart fN fT
  rw [z, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (f _), ← k.inf, k.rk_eq inf_le_left x, k.rk_eq (inf_le_left.trans inf_le_left) (Class.inf _ x y), ← sub_mul,
    ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← w, ← C.hom.map_space mN, ← C.hom.emb.map_inf (v.const_space mN) c,
    C.hom.emb.exc_apply_apply (Class.inf _ (v.const_space mN) c) (v.toGround.const_D mN mT apart fN fT), C.hom.emb.rk_eq (v.const_space mN)]

namespace StretchedReading₂.Pulls
variable {C : StretchedReading₂ v Y} (h : C.Pulls Φ) {A : Ω.Sub ι}
include h

theorem reads (m : (v.field.toClass ⊓ On Y.sitesᶜ) A) : Reads Y (C.point · A) (value Y (C.point · A)) := by
  obtain @⟨Y, C, r, p, -⟩ := h
  exact Classical.epsilon_spec ⟨_, reads_stretch (C.φ.reads ⟨(onField_mem C.hom m.1).1, (onField C.hom).on m.1 m.2⟩) p⟩

theorem const (m : v.const A) : ∃ X, ∀ y, C.point y A = X := by obtain @⟨Y, C, r, p, -⟩ := h; exact ⟨_, point_const (Y := Y) C m⟩

theorem on_value (m : v.const A) (o : On Y.sitesᶜ A) : On Y.sitesᶜ (value Y (C.point · A)) := by
  obtain ⟨X, e⟩ := h.const m
  obtain ⟨y⟩ := Y.gauss.mean.nonempty
  have k : On Y.sitesᶜ X := e y ▸ (C.point y).on (v.const_le m) o
  simpa only [e, (Reads.const k).value_eq]

theorem exists_val : ∃ φ : ops (v.field.toClass ⊓ On Y.sitesᶜ) →+* K.Map Unit Unit, ∀ x, Val Y (C.op ⟨x.1, x.2.1⟩) (φ x) := by
  obtain ⟨φ, e⟩ := exists_op (K := K) (Q := v.field.toClass ⊓ On Y.sitesᶜ)
    { toFun X := value Y (C.point · X)
      map_inf a b := by simpa only [(C.point _).map_inf a.1 b.1] using ((h.reads a).inf (h.reads b)).value_eq
      map_map f _ a := by simpa only [(C.point _).map_map f a.1] using ((h.reads a).map f).value_eq
      map_comap f _ a := by simpa only [(C.point _).map_comap f a.1] using ((h.reads a).comap f).value_eq
      rk_eq a := by simp [(h.reads a).rk_eq, (C.point _).rk_eq a.1] }
  exact ⟨φ, fun x => by simp only [Val, e, C.graph_op]; exact h.reads x.2⟩

theorem val (x : Fn v) (o : On Y.sitesᶜ x.1.graph) : ∃ φ, Val Y (C.op x) φ := let ⟨_, k⟩ := h.exists_val; ⟨_, (k ⟨x.1, x.2, o⟩ :)⟩

theorem split (three : 2 < n) (late : Late v.toGround w atTop T ψ fun _ => ⊥) (off : Disjoint T.sites Y.sites) :
    Split atTop (fun _ : ℕ => Y) (fun _ (o : Option Unit) y => C.point y (o.elim ⊥ fun _ => T.K v.pt ψ)) ((n + 1) • (w + 4) • Φ 1) := by
  obtain @⟨Y, C, r, p, h⟩ := h
  obtain ⟨F, inv⟩ := h.framed
  have k := late.split_on (fun _ : ℕ => C) three (F.pull_pos inv (w := 1) fun _ => one_pos) (fun _ => h.stretch le_rfl) tendsto_id fun _ => ⟨off, Class.bot _⟩
  rw [show C.parts T ψ ⊥ = fun o y => Map.point C y (o.elim ⊥ fun _ => T.K v.pt ψ) by ext1 (_ | _) <;> ext1 <;> simp [Covering.parts, point_K C (late.within.mem ())],
    show (r • Φ) 1 = r • Φ 1 from rfl, smul_comm _ r, smul_comm _ r] at k
  generalize (n + 1) • (w + 4) • Φ 1 = m at k
  refine ⟨fun j => nonneg_of_mul_nonneg_right (k.nonneg j) p, k.off, fun i ε e => (k.splits i _ (lt_min e (mul_pos p e))).mono fun _ ⟨u, q, s⟩ => ?_⟩
  have le : min ε (r * ε) • std n 1 ≤ r • ε • std n 1 := mul_smul r ε (std n 1) ▸ smul_le_smul_of_nonneg_right inf_le_right (Filling.Divisor.std_nonneg zero_le_one)
  exact ⟨u, q, ⟨Y.forms_mono le s.narrow.mem, (sub_le_sub_left inf_le_left 1).trans s.narrow.rank⟩, fun o => Y.forms_mono (b := r • _) (by
    rw [smul_add]; exact add_le_add (by simp [Filling.Divisor.corner]) le) (s.mem o), fun o => (s.into o).trans inf_le_left, s.fixes.trans inf_le_left⟩

theorem volume : ∃ c, ∀ w : Width, w.Pos → (std n (Φ w)).volume = c * G.vol w := by
  obtain @⟨Y, C, r, p, -, F, inv⟩ := h
  refine ⟨F.degree / (Y.stretch p).unit, fun w q => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (Y.stretch p).unit_pos.ne', mul_comm, ← (Y.stretch p).rk_frame]
  exact (F.rk_frame (D := r • std n (Φ w)) fun k => by simpa using F.pull_pos inv q k).trans (by simpa using congr(F.degree * G.vol $(inv w)))

theorem count {Γ} (mN : N ∈ v.frames) (mT : T ∈ v.frames) (fN : S.Fits N ψ) (fT : S.Fits T ψ) (c : v.const Γ) (o : On U Γ) (sub : T.sites ⊆ U) (u : U.Countable)
    (d : Disjoint Y.sites U) (d' : Disjoint N.sites (Y.sites ∪ U)) (e : deg D = Φ N.width) :
    exc (N.space ⊓ Γ) (N.D T ψ) * (rk (Y.frame D) / rk N.space) ≤ exc (Y.frame D ⊓ (value Y (C.point · Γ)).pow _) (sections Y D (C.point · (T.K v.pt ψ))) := by
  obtain @⟨Y, C, r, p, h⟩ := h
  obtain ⟨F, -⟩ := h.framed
  have a := (reads_stretch (.const (Y := Y) (On.compl (C.hom.emb.on c o) d)) p).value_eq
  have b := sections_stretch (D := D) ((F.algebraic (C.fits mT fT).mem).reads (d.mono_right ((C.hom.sites_eq mT).trans_subset sub)) ψ) p
  simp only [← point_K C mT] at b
  rw [← funext (point_const C c)] at a
  have k := excess_le_coverMixed h (D := r • D) mN mT fN fT c o sub u d d' (by simp [e])
  simp only [Cover.mixed, ← point_K C mT] at k
  rw [← a, ← b] at k; exact k

end StretchedReading₂.Pulls

theorem card_mul_le {α : Type} [DecidableEq α] {e s : α → K.Map ι ι} {ρ : K.Map ι ι} (h : ∀ a b, s a * e b = if a = b then ρ else 0) (X) (t : Finset α) :
    #t * rk (ρ.image X) ≤ rk (t.sup (e · |>.image X)) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a t m k =>
    have l : rk (ρ.image X) ≤ exc ((e a).image X) (t.sup (e · |>.image X)) := by
      rw [← show (s a).comp (e a) = ρ from (h a a).trans (by simp), Lin.Map.image_comp, Lin.Map.rk_image]
      exact excess_mono₃ le_rfl (Finset.sup_le fun b l => image_le_iff.2 fun x _ => by simpa [(ne_of_mem_of_not_mem l m).symm] using congr($(h a b) x))
    rw [sup_insert, card_insert_of_notMem m]; rw [exc] at l; push_cast; linarith

theorem excess_image_le_rk_image_sub (f g : K.Map ι ι) (X) : exc (f.image X) (g.image X) ≤ rk ((f - g).image X) :=
  (excess_mono₃ (show f.image X ≤ (f - g).image X ⊔ g.image X from image_le_iff.2 fun x m => Lin.Map.mem_preimage.2
    (mem_sup.2 ⟨_, mem_image.2 ⟨x, m, rfl⟩, _, mem_image.2 ⟨x, m, rfl⟩, by simp⟩)) le_rfl).trans ((excess_sup_le₂ ..).trans (by rw [excess_self₃, add_zero]; exact excess_le_rk₂ ..))

theorem rk_sup_le_of {k : ℕ} {A B : Fin k → K.Sub ι} (h : ∀ l, exc (A l) (B l) ≤ η) : rk (univ.sup A) ≤ rk (univ.sup B) + k * η := by
  have (s : Finset _) : exc (s.sup A) (s.sup B) ≤ #s * η := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ k => grw [sup_cons, sup_cons, excess_sup_sup, k, h, card_cons]; push_cast; linarith
  simpa [add_comm] using (excess_triangle₄ _ _ ⊥).trans (add_le_add (this univ) le_rfl)

set_option maxHeartbeats 800000 in
theorem Row.count {k} (A : Row v U T ψ k) {C : StretchedReading₂ v Y} (h : C.Pulls Φ) {m} (split : Split atTop (fun _ : ℕ => Y) (fun _ (o : Option Unit) y => C.point y (o.elim ⊥ fun _ => T.K v.pt ψ)) m)
    (big : n ^ 3 • m ≤ deg D) (mN : N ∈ v.frames) (fN : S.Fits N ψ) (cU : U.Countable) (d : Disjoint Y.sites U) (d' : Disjoint N.sites (Y.sites ∪ U)) (e : deg D = Φ N.width)
    {u q χ} {g : Fin k → _} (narrow : Y.Narrow η u) (au : Y.Acts E D u) (acts : ∀ l, Y.Acts E F (g l)) (vq : Val Y q χ) (full : 1 - η ≤ Y.gauss.mean fun y => rk (q y).range)
    (near : ∀ l, (Y.gauss.mean fun y => rk (q y * C.op (A.y l) y * Bop.val (u y) - Bop.val (g l y)).range) ≤ η) :
    Y.unit * (A.R * exc (N.space ⊓ A.Γ) (N.D T ψ) / rk N.space * D.volume - k * (D.volume - (1 - η) * E.volume) - (k + 1) * (D + std n (m + 1)).volume * η) ≤
      rk (univ.sup fun l => (Y.act E F (g l)).range) := by
  have oK := On.mono (T.on_K v.pt ψ) A.on.1
  have reads := h.reads ⟨v.field_K A.mem ψ, On.compl oK d⟩
  have thick : Y.frame D ⊓ (Y.gauss.jet D (D + std n (m + 1))).preimage ((value Y (C.point · (T.K v.pt ψ))).pow _) ≤ sections Y D (C.point · (T.K v.pt ψ)) := by
    have r (o : Option Unit) := h.reads (A := o.elim ⊥ fun _ => T.K v.pt ψ) (o.rec (Class.bot _) fun _ => ⟨v.field_K A.mem ψ, On.compl oK d⟩)
    exact (excess_eq_zero₂.1 (Asymptotics.isLittleO_const_const_iff.1 (below_relations split big (fun _ => r) (fun _ => bounded_const _) (B := fun _ => value Y (C.point · (T.K v.pt ψ)))
      fun _ => by convert reads; simp [total, Finset.sup_univ_eq_iSup, iSup_option]))).trans (Finset.sup_le fun o _ => (r o).sections_mono reads (by cases o <;> simp))
  generalize D + std n (m + 1) = H at thick ⊢
  obtain ⟨φ, val⟩ := h.exists_val
  obtain ⟨p, cp, op, pp, rp⟩ := exists_idem_off v.rich A.const.1 A.on.2.1 Y.countable cU d
  obtain ⟨π, mπ, oπ, ππ, rπ⟩ := exists_idem_off v.rich_field (v.field_K A.mem ψ) oK Y.countable cU d
  obtain ⟨s, left⟩ := A.exists_left ⟨_, op_sub op_one mπ⟩ (v.const_le cp) (rp.trans_le A.const.2) (rπ ▸ range_le_ker ππ)
  choose c cc spans using fun q => A.spans q cp rp.le
  have oe (q) := On.compl (A.on.2.2.1 q) d; have oy (l) := On.compl (A.on.2.2.2 l) d
  obtain ⟨σ, -, same, off⟩ := Twigs.exists_move (x := Sum.elim ![p, π] (Sum.elim (A.e · |>.1) (A.y · |>.1))) Y.countable cU d (Sum.rec (Fin.forall_fin_two.2 ⟨op, oπ⟩) (Sum.rec oe oy))
    (Sum.elim (s · |>.1) c.uncurry)
  simp only [Sum.forall, Fin.forall_fin_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at same
  let Δ := (Reduction.ValuationRanks.Valuations.diag (Fin (Y.dim H))).comp φ
  let J (D) := (Y.gauss.jet D H).image (Y.frame D)
  have inside (D) : J D ≤ Y.gauss.jets H := (Lin.Map.image_mono _ le_top).trans (Y.gauss.range_le ..)
  have jet {D a} (m : Y.Acts E D a) : (Y.gauss.jet D H).image ((Y.act E D a).image (Y.frame E)) = (Y.gauss.onJets H a).image (J E) := by
    rw [← Lin.Map.image_comp, Y.gauss.jet_act _ m.1 m.2, Lin.Map.image_comp]
  let y (l) := Δ ⟨(A.y l).1, (A.y l).2, oy l⟩
  have h₁ : exc (N.space ⊓ A.Γ) (N.D T ψ) * (rk (Y.frame D) / rk N.space) ≤ rk ((Δ ((1 - ⟨π, mπ, oπ⟩) * ⟨p, v.const_le cp, op⟩)).image (J D)) := by
    have a := (val ⟨π, mπ, oπ⟩).range.value_eq; have b := (val ⟨p, v.const_le cp, op⟩).range.value_eq
    simp only [C.range_op, rπ, rp] at a b
    refine (h.count mN A.mem fN A.fits A.const.1 A.on.2.1 A.on.1 cU d d' e).trans ((excess_mono₃ le_rfl ((inf_le_inf_right _ (inf_le_left (b := (value Y (C.point · A.Γ)).pow _))).trans thick)).trans ?_)
    rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, FilledFibreForms.excess_preimage₄, map_mul, show ∀ f g : K.Map (Fin (Y.dim H)) (Fin (Y.dim H)), (f * g).image (J D) = f.image (g.image (J D)) from fun _ _ => Lin.Map.image_comp .., Lin.Map.rk_image]
    refine excess_mono₃ (fun x m => mem_image.2 ⟨x, Lin.Map.image_mono _ inf_le_left m, funext fun i => ?_⟩) fun x m => mem_pow.2 fun i => a ▸ mem_image.2 ⟨fun _ => x i, mem_top, funext fun _ => ?_⟩
    · obtain ⟨z, -, e⟩ := mem_image.1 (b ▸ mem_pow.1 ((HodgeMetricFramesVote.image_pow (On.indep_compl (Y.gauss.on_jet D H) (h.on_value A.const.1 (On.compl A.on.2.1 d)))).le (Lin.Map.image_mono _ inf_le_right m)).2 i)
      simpa [Δ, diag_apply, e] using congr($((map_mul φ ..).symm.trans (congrArg φ (Subtype.ext pp : (⟨p, v.const_le cp, op⟩ * ⟨p, v.const_le cp, op⟩ : ops (v.field.toClass ⊓ On Y.sitesᶜ)) = ⟨p, v.const_le cp, op⟩))) z ())
    · exact .symm (by simpa [Δ, diag_apply, sub_eq_zero] using congrFun (mem_bot.1 (Lin.Map.mem_preimage.1 m)) i)
  have h₂ := card_mul_le (e := fun q => Δ (⟨(A.e q).1, (A.e q).2, oe q⟩ * ⟨p, v.const_le cp, op⟩)) (s := fun q => Δ ⟨σ • (s q).1, by simpa using (mem_ops.1 (s q).2 :), off (.inl q)⟩)
    (ρ := Δ ((1 - ⟨π, mπ, oπ⟩) * ⟨p, v.const_le cp, op⟩)) (fun a b => by
      rw [← map_mul, ← map_zero Δ, ← apply_ite Δ]
      exact congrArg Δ (Subtype.ext (by simpa [apply_ite Subtype.val, smul_mul', smul_sub, same] using congr(σ • $(left a b))))) (J D) univ
  replace h₂ := h₂.trans (rk_mono (b := univ.sup (y · |>.image (J D))) <| Finset.sup_le fun q _ => image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <| by
    have k (l) : v.const (σ • c q l).graph := by simpa using cc q l
    rw [show (⟨(A.e q).1, (A.e q).2, oe q⟩ * ⟨p, v.const_le cp, op⟩ : ops (v.field.toClass ⊓ On Y.sitesᶜ)) = ∑ l, ⟨(A.y l).1, (A.y l).2, oy l⟩ * ⟨σ • c q l, v.const_le (k l), off (.inr (q, l))⟩ from
      Subtype.ext (by simpa [Finset.smul_sum, smul_mul', same] using congr(σ • $(spans q)).symm), map_sum, Lin.Map.sum_apply]
    refine sum_mem fun l i => le_sup (f := (y · |>.image (J D))) i (mem_image.2 ⟨_, diag_mem (On.indep_compl (Class.HasMap.image (Y.gauss.on_jet D H) (Y.on_frame D)) ?_) m, congr($(map_mul Δ _ ⟨σ • c q l, v.const_le (k l), off (.inr (q, l))⟩) x).symm⟩)
    simpa only [← Reads.value_eq (val _), C.graph_op] using h.on_value (k l) (off (.inr (q, l))))
  have h₃ := rk_sup_le_of (A := (y · |>.image (J D))) (B := (y · |>.image ((Y.gauss.onJets H u).image (J E)))) fun l =>
    (Lin.Map.excess_image_le₄ ..).trans (jet au ▸ (Lin.Map.excess_image_le₄ ..).trans (Fibre.excess_frame_image_act_le_of_narrow narrow au))
  have h₄ (X) (l : X ≤ Y.gauss.jets H) : rk X ≤ rk ((dg χ).image X) + rk (Y.frame H) * η := by
    have a := vq.rk_sub (.form (D := 0) (a := 0) (zero_mem _) .zero) H
    simp only [Y.gauss.value_zero, Pi.zero_apply, map_zero, sub_zero] at a
    have b := Lin.Map.excess_image_le₄ (dg χ) (Y.gauss.jets H) X
    rw [excess_of_ge₂ l, excess_of_ge₂ (Lin.Map.image_mono _ l), a, Y.gauss.rk_jets] at b
    linear_combination b + mul_le_mul_of_nonneg_left full (rk_nonneg (Y.frame H))
  specialize h₄ (univ.sup (y · |>.image ((Y.gauss.onJets H u).image (J E)))) (Finset.sup_le fun l _ =>
    (Lin.Map.image_mono _ ((Lin.Map.image_mono _ (inside E)).trans ((Val.form au.1 au.2).stable H))).trans ((val _).stable H))
  have h₅ := rk_sup_le_of (η := rk (Y.frame H) * η) (A := fun l => (dg χ).image ((y l).image ((Y.gauss.onJets H u).image (J E)))) (B := fun l => (Y.gauss.jet F H).image (Y.act E F (g l)).range) fun l => by
    refine le_trans ?_ ((((vq.mul (val ⟨(A.y l).1, (A.y l).2, oy l⟩)).mul (.form au.1 au.2)).rk_sub (.form (acts l).1 (acts l).2) H).trans_le (mul_le_mul_of_nonneg_left (near l) (rk_nonneg _)))
    rw [← (acts l).image_frame, jet (acts l), ← Lin.Map.image_comp, ← Lin.Map.image_comp, map_sub, map_mul, map_mul]
    exact (excess_image_le_rk_image_sub ..).trans (rk_mono (Lin.Map.image_mono _ (inside E)))
  have h₆ := Lin.Map.rk_image_le (Y.gauss.jet F H) (univ.sup fun l => (Y.act E F (g l)).range)
  rw [image_finsetSup] at h₄ h₆
  simp only [Y.rk_frame, card_univ, Fintype.card_fin] at h₁ h₂ h₄ h₅
  linear_combination (A.R : ℝ) * h₁ + h₂ + h₃ + h₄ + h₅ + h₆

end SteinbergForms.Canonical.Map
