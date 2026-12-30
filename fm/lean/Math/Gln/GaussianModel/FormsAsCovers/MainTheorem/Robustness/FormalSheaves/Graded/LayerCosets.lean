import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.LayerProducts
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.CosetApproximateGenerators
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.Constants

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 800000

variable {H ℒ 𝔎 Λ W : Type} [Group H] [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} [Ring Λ] [AddCommGroup W] [Module Λ W] {G : Gauge Λ}

structure Family (H : Type) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  g : I → H

attribute [instance] Family.fin Family.nonempty

variable (H) in
def families : Filter (Family H) := ⨅ P : {P // Often (H := H) P}, 𝓟 {x | P.1 x.I x.g}

instance : (families H).NeBot := (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {Z} fin =>
  have := fin.to_subtype; have ⟨I, _, _, g, h⟩ := Often.exists (P := fun i => ((Finite.equivFin Z).symm i).1.1) fun i => ((Finite.equivFin Z).symm i).1.2
  ⟨⟨I, g⟩, Set.mem_iInter₂.2 fun P m => ((Finite.equivFin Z).symm.surjective.forall (p := fun P => P.1.1 I g)).2 h ⟨P, m⟩⟩

theorem Often.eventually {P} (h : Often (H := H) P) : ∀ᶠ x in families H, P x.I x.g := mem_iInf_of_mem ⟨P, h⟩ (mem_principal_self _)

variable (Q mem 𝓒 H) in
structure LayerParameters where
  act : 𝓒.Action 𝕊 H
  ι : H →* 𝔾
  same (g : H × H) : act.act g = turn Q mem (ι g.1, ι g.2)
  (C C₀ ν r₁ r₂ r₃ : ℝ)
  (b u top τ : ℚ)
  𝓔 : Set ℚ
  hom : letI := Formula.sequences M ι; M.X.geometry.Uniform (ℕ → H) C
  pure : (𝕊).IsPure
  small : 𝓒.IsSmall 𝕊 C₀
  direct (y : Bool) : ∃ 𝓢 Φ, IsDirect Q mem y ν τ 𝓢 Φ
  counts : act.Counts IsMade C b 𝓔 r₁ r₂
  range : top ∈ Set.Icc (5 * b) τ
  pos₁ : 0 < r₁
  pos₃ : 0 < r₃
  room : u ∈ Set.Ioc 0 b ∧ C * u < b
  indexMulColengthLe (l : ℒ) : 𝓒.index l * (𝕊).colength (𝓒.set l) (deg (top, 5 * b)) ≤ .ofReal (r₃ * u ^ (𝕊).d)

namespace LayerParameters
variable (P : LayerParameters Q mem H 𝓒)

abbrev stages := Layer.stages Q mem (fun _ => P.ν) fun _ => P.τ
abbrev R (r : ℝ) : ℝ≥0∞ := .ofReal (r * P.ν / (𝕊).vol)
abbrev aim (y : Bool) {t : ℚ} (l : t ≤ P.top) (w : ℚ) (𝓣 : Finset ℚ) : DirectImageDegrees Q mem := ⟨y, P.ν, P.τ, t, w, 𝓣, l.trans P.range.2, P.direct y⟩

theorem total (l) {t T : ℚ} (x : t ≤ P.top) (y : T ≤ 5 * P.b) : 𝓒.index l * (𝕊).colength (𝓒.set l) (deg (t, T)) ≤ .ofReal (P.r₃ * P.u ^ (𝕊).d) :=
  (mul_le_mul_right (P.pure.mono _ (b := deg (P.top, 5 * P.b)) ⟨Rat.cast_le.2 x, Rat.cast_le.2 y⟩) _).trans (P.indexMulColengthLe l)

structure Layers where
  J : Type
  [fin : Fintype J]
  [order : LinearOrder J]
  𝔪 : J → Gens (𝕊).R
  chain : P.act.levels.IsChain 𝔪 (P.b, P.b)
  made (j : J) : IsMade (𝔪 j)

attribute [instance] Layers.fin Layers.order

structure Place extends Family H where
  l : ℒ
  c : {c // P.act.incl c ∈ 𝓒.cell ⊥}

def places : Filter P.Place := (families H).bind fun g => atTop.bind fun l => ⨆ c, Pure.pure ⟨g, l, c⟩

variable {P}

theorem eventually_places {f : P.Place → Prop} : (∀ᶠ p in P.places, f p) ↔ ∀ᶠ g in families H, ∀ᶠ l in atTop, ∀ c, f ⟨g, l, c⟩ := by
  simp only [places, eventually_bind, eventually_iSup, eventually_pure]

namespace Place
variable (p : P.Place) (X : P.Layers)

abbrev rels : Gens (𝕊).R := (𝕊).rels (𝓒.box (P.act.shift (p.c.1, 1) p.l) .univ)
abbrev top (ω : p.I × X.J) : Gens (𝕊).R := conjs P.act X.𝔪 p.c (p.g ω.1) ω.2
abbrev bot (ω : p.I × X.J) : Gens (𝕊).R := conjRel P.act X.𝔪 p.c p.l (p.g ω.1) ω.2

theorem off (ω) : ∀ q ∈ p.top X ω, Lies (Set.range spare)ᶜ q.2 :=
  Set.forall_mem_image.2 fun q m => ((X.made _).off q m).of fun x e => (P.act.copy _ x q.2).symm.trans (congrArg (P.act.act _) e)

theorem spans_top (ω) : Spans 𝕊 (p.top X ω) := spans_of ((P.act.respects _).subset ((X.chain.isLocal _).subset ⊥)) (p.off X ω)

theorem spans_bot (ω) : Spans 𝕊 (p.bot X ω) :=
  (spans_of (Set.iUnion₂_subset fun i _ => (p.spans_top X (ω.1, i)).1) fun q m => let ⟨i, _, m⟩ := Set.mem_iUnion₂.1 m; p.off X (ω.1, i) q m).union (spans_rels _)

def Mean (f : p.I × X.J → ℝ≥0∞) (e : ℝ≥0∞) : Prop := 𝓒.index p.l * ∑ ω, f ω ≤ Fintype.card p.I * e

variable {p X} {f g : p.I × X.J → ℝ≥0∞} {e e' : ℝ≥0∞}

theorem Mean.add (a : p.Mean X f e) (b : p.Mean X g e') : p.Mean X (fun ω => f ω + g ω) (e + e') := by
  rw [Mean, Finset.sum_add_distrib, mul_add, mul_add]; exact add_le_add a b

theorem Mean.mono (a : p.Mean X f e) (l : ∀ ω, g ω ≤ f ω) (k : e ≤ e') : p.Mean X g e' :=
  (mul_le_mul_right (Finset.sum_le_sum fun ω _ => l ω) _).trans (le_trans a (mul_le_mul_right k _))

end Place

namespace Layers
variable (X : P.Layers) {t T : ℚ} {ζ : ℝ≥0∞} {𝓣 : Finset ℚ}

theorem eventually_layer_bound (l : t ≤ P.top) (pζ : 0 < ζ) : ∀ᶠ p in P.places,
    (P.aim true l (2 * P.b) {5 * P.b}).CopiesNearlyGenerated (p.top X) (p.bot X) (p.top X) (𝓒.index p.l) (Fintype.card p.I * P.R P.r₃) (Fintype.card p.I * ζ) := by
  have pb := P.counts.pos; have pb' : (0 : ℝ) < P.b := by positivity
  obtain ⟨_, often, h⟩ := exists_often_of_sum_excess_layers_le P.act P.same P.hom P.pure P.small X.chain X.made (P.aim true l (2 * P.b) {5 * P.b}) pb.le (show P.b < 2 * P.b by linarith)
    (lt_add_of_pos_right _ P.room.1.1) (by simp only [Finset.mem_singleton, forall_eq]; push_cast; constructor <;> linarith [P.room.2]) P.pos₃ pζ le_rfl id (l₁ := ⊥) fun k _ => by
      rw [Rat.cast_add, add_sub_cancel_left]
      exact (mul_le_mul_right (sum_layers P.act X.chain ..).le _).trans (P.total k l (T := 2 * P.b + P.u) (by linarith [P.room.1.2]))
  exact eventually_places.2 (often.eventually.mono fun g k => (h g.I g.g k).mono fun l h c => h c)

theorem exists_serves [IsDirectedOrder ℒ] (l : T ≤ 5 * P.b) (sub : ↑𝓣 ⊆ P.𝓔) (ne : 𝓣.Nonempty) (pζ : 0 < ζ) : ∃ cost : X.J → ℝ≥0∞, ∑ j, cost j ≤ P.R P.r₂ ∧
    ∀ᶠ p : P.Place in P.places, ∀ᶠ s : Stage Q mem _ _ in P.stages, ∀ j : X.J, let F (𝔞 : p.I × X.J → Gens (𝕊).R) (ω : p.I × Fin (𝓒.index p.l)) := img false (s.Φ false) T (s.cut (𝔞 (ω.1, j)))
      ∃ (β : Type) (_ : Fintype β) (u : β → p.I × Fin (𝓒.index p.l) → M.X.Lim), Fintype.card β ≤ Fintype.card p.I * cost j ∧
        Serves 𝕐 (F (p.top X)) (F (p.bot X)) (F (p.top X)) (2 * P.b) 𝓣 (Fintype.card p.I * ζ) Λ s.𝓡 u := by
  obtain ⟨pb, ⟨u, pu, r, lr, room, main⟩, -⟩ := P.counts
  obtain ⟨cost, l₁, sum, each⟩ := cost_exists_layer_length_bound P.act P.pure P.small X.chain (D := deg (2 * P.b + u, T)) lr.1 lr.2 (show (0 : ℝ) < u ^ (𝕊).d by positivity) fun k =>
    le_trans (mul_le_mul_right (P.pure.mono _ (by rw [deg_apply]; constructor <;> dsimp only <;> norm_cast)) _) (main k)
  have pν : 0 < P.ν := let ⟨_, _, h⟩ := P.direct true; h.comes.pos
  have pv := (𝕊).vol_pos
  refine ⟨(P.R <| cost ·), ?_, ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := (each i).1; positivity, ← Finset.sum_div, ← Finset.sum_mul]; unfold R; gcongr
  choose _ often h using fun j => exists_often_of_sum_excess_layers_le P.act P.same P.hom P.pure P.small X.chain X.made (P.aim false (l.trans P.range.1) (2 * P.b) 𝓣) pb.le (show P.b < 2 * P.b by linarith)
    (lt_add_of_pos_right _ pu) (fun t m => ⟨show 2 * P.b < t by linarith [(room t (sub m)).1], by simpa using (room t (sub m)).2⟩) (each j).1 pζ le_rfl (fun _ : Unit => j)
    (l₁ := l₁) fun k le => by rw [Rat.cast_add, add_sub_cancel_left, Fintype.sum_unique]; exact (each j).2 k le
  refine eventually_places.2 ((eventually_all.2 (often · |>.eventually)).mono fun g k => (eventually_all.2 fun j => h j g.I g.g (k j)).mono fun k h c => eventually_all.2 fun j => ?_)
  have cheap := (h j c).nearlyGeneratedBy_copies ne (fun x => Place.spans_top ⟨g, k, c⟩ X (x.1, j)) (fun x => Place.spans_bot ⟨g, k, c⟩ X (x.1, j)) ((Equiv.prodPUnit g.I).symm.prodCongr (.refl _))
  refine cheap.stages (ν := fun _ => P.ν) (τ := fun _ => P.τ) rfl rfl fun {𝓢 Φ} _ cert sub count => ?_
  obtain ⟨_, rfl, β, _, u, card, inside, le⟩ := cert
  filter_upwards [eventually_serves (Λ := Λ) sub count inside le] with 𝓡 serves s
  rintro rfl rfl rfl
  exact ⟨β, inferInstance, u, card, serves⟩

variable (const : consts M.X.Lim →+* Module.End Λ W) {m : ℝ≥0} (size : .ofReal (P.ν / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m)
include size

theorem eventually_kleiman_bound (l : t ≤ P.top) (pζ : 0 < ζ) : ∀ᶠ p in P.places, ∀ᶠ s in P.stages, ∀ Z, (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z → ∀ x, s.Has x.1 x.2 →
    p.Mean X (fun ω => cokernelLength₂ G const (s.flat true) (s.cut (p.top X ω)) (s.times const true (p.bot X ω) ⊤ ⊔ (Z ·.2)) (prods const (s.flat true) {unsharedSection Q mem true x} ⊤) (t, 5 * P.b))
      (m * ζ + P.R P.r₃ * (tensorSubquotient const (s.π true) ⊤ (Z ⊔ spread const (s.π true) {x})).len G (3 * P.b)) := by
  filter_upwards [X.eventually_layer_bound l pζ] with p fair
  have e : p.top X = fun ω => (p.top X ω).mul (gens {(0, 1)}) := funext fun ω => by rw [gens, Set.image_singleton, Prod.map, map_zero]; exact (Gens.mul_one _).symm
  nth_rw 1 [e] at fair
  filter_upwards [DirectImageDegrees.CopiesNearlyGenerated.eventually_near (ν := fun _ => P.ν) (τ := fun _ => P.τ) (B := fun _ => {(0, 1)}) const fair ⟨rfl, rfl, rfl, Finset.mem_singleton_self _⟩ (p.spans_bot X) (p.off X)
    (fun _ _ e => ⟨1, e ▸ map_one _⟩) size] with s near Z st x has
  replace near := near (fun _ => Set.singleton_subset_iff.2 s.𝓢.one_mem) _ (st.sup (stable_spread (𝔞 := {x}) (s.model true) s.full (Set.singleton_subset_iff.2 has.1)))
  rw [show 5 * P.b - (P.aim true l (2 * P.b) {5 * P.b}).w = 3 * P.b by dsimp only; ring] at near
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun ω _ => G.mono (congrFun (prods_one (s.isRep true) (s.cut_subset _)) _).ge ?_) _) (near.trans_eq (by ring))
  rw [← Set.image_singleton (f := unsharedSection Q mem true), s.prods_unsharedSection (𝔵 := {x}) const true (s.cut_subset _) fun _ e => e ▸ has]
  refine sup_le (le_sup_of_le_left le_sup_left) ((prods_sup (Y := fun E : ℚ × ℚ => Z E.2) (Z := fun E : ℚ × ℚ => spread const (s.π true) {x} E.2)).trans_le (sup_le_sup_right (le_sup_of_le_right ?_) _))
  exact s.times_le const st _ _

theorem fills [IsDirectedOrder ℒ] (l : T ≤ 5 * P.b) (mt : t ∈ P.𝓔) (pζ : 0 < ζ) : ∀ᶠ p in P.places, ∀ᶠ s in P.stages, ∀ 𝔶 : X.J → Set (ℚ × M.X.Lim), (∀ j, ∀ x ∈ 𝔶 j, s.Has x.1 x.2) →
    (∀ j, (𝕐).G ((𝕐).Γ (t - 2 * P.b : ℚ)) (idealInDegree 𝕐 (𝔶 j) (t - 2 * P.b)) ≤ ζ) →
    p.Mean X (fun ω => cokernelLength₂ G const (s.flat true) (s.cut (p.top X ω)) (s.times const true (p.bot X ω) ⊤) (prods const (s.flat true) (unsharedSection Q mem false '' 𝔶 ω.2) ⊤) (t, T))
      (m * ζ + P.R P.r₂ * (m * ζ)) := by
  obtain ⟨cost, sum, h⟩ := X.exists_serves (Λ := Λ) (𝓣 := {t}) l (by simpa) (by simp) (ENNReal.div_pos pζ.ne' (b := Fintype.card X.J) (by simp))
  refine h.mono fun p h => h.mono fun s h 𝔶 has onto => ?_
  obtain ⟨k, mirror⟩ := s.exists_mirror
  rw [Place.Mean, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun j => m * (Fintype.card p.I * (ζ / Fintype.card X.J)) + Fintype.card p.I * cost j * (m * ζ)) fun j _ => ?_).trans ?_
  · obtain ⟨β, _, u, card, serves⟩ := h j
    refine le_trans (le_of_eq ?_) ((serves.cokernelLength_le_kleiman (s.thick const false size) (stable_spread (s.model false) s.full (has j · · |>.1)) (Finset.mem_singleton_self t)).trans
      (add_le_add le_rfl (mul_le_mul' card ((len_spread (s.model false) s.full size (has j · · |>.1) _).trans (mul_le_mul_right (onto j) _)))))
    rw [Fintype.sum_prod_type_right]; dsimp only
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← mirror.cokernelLength_eq_of_isUnitTranslate G (s.cut_subset _) (mirror.prods (s.cut_subset _) .top) (mirror.prods (Set.image_subset_iff.2 (has j · · |>.unsharedSection false)) .top), cokernelLength₂, cokernelLength₂,
      s.prods_unsharedSection const false (s.cut_subset _) (has j), s.prods_img, s.prods_img, s.prods_img]; rfl
  grw [← sum]; nth_grw 3 [← ENNReal.mul_div_le (a := Fintype.card X.J) (b := ζ)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; exact le_of_eq (by ring)

end Layers
end LayerParameters
end FormsAsCovers.Blur.ModuleRanks.Layer
