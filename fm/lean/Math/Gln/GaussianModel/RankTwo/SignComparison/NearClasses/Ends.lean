import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.StageDiagonal
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Square Filter Topology ValuedField Heights Lift.Near
open Lattices (G fricke)

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  (𝒢 : Heights.Ground Q R j) (𝓛 : Heights.Legs S j) {ι : Type} [Finite ι] {a : Leg} {c : ℝ}
set_option linter.unusedSectionVars false

variable (L S) in
structure End extends Symmetry S where
  point : G → G
  op {ι : Type} [Finite ι] : (Posn → L.Sub ι) → Posn → L.Sub ι
  plane_point (g) : (point g : Lattices.Lat) = g
  emb_value (g m) : emb (S.value g m) = S.value (point g) (member m)

namespace End

variable (L S) in
protected abbrev id : End L S := ⟨⟨.id Ω, id, Function.bijective_id, fun _ => rfl, by simp⟩, id, id, fun _ => rfl, fun _ _ => rfl⟩

variable (Θ S a) in
abbrev turn : End L S where
  emb := (S.act (.ofLegs a a)).comp S.mirror
  member m := m.mirror * Member.ofLegs a a
  bijective := by exact (Group.mulRight_bijective (Member.ofLegs a a)).comp (Function.Involutive.bijective Member.mirror_mirror)
  emb_member := by simp
  onto X := ⟨fun h => ⟨S.mirror (S.act (.ofLegs a a)⁻¹ X), by simpa [S.mirror_mirror]⟩, by rintro ⟨_, h, rfl⟩; simpa⟩
  point g := g * fricke
  op A t := Θ.tr (t + posn a.log) (A (-t))
  plane_point := by simp
  emb_value := by simp [S.act_value]

abbrev net (𝓔 : End L S) (𝒩 : Net) : Net := { 𝒩 with point c k := 𝓔.point (𝒩.point c k) }

structure Acts (𝓔 : End L S) (μ : SitedFieldEmbedding E E) (r : ℝ) : Prop where
  stands {ι : Type} [Finite ι] {A} {X : E.Sub ι} : Stands 𝒢 A X → Stands 𝒢 (𝓔.op A) (μ X)
  const {ι : Type} [Finite ι] (C : S.const.lin.Sub ι) : μ (j C) = j (𝓔.const C)
  neutral {ι : Type} [Finite ι] {X : E.Sub ι} : 𝓛.neutral X → μ X = X
  mem : r ∈ Set.Ioc 0 1
  excMod {ι : Type} [Finite ι] (X Z : E.Sub ι) {θ} : 0 < θ → excMod (r * θ) (𝓛.emb 0 (μ X)) (𝓛.emb 0 (μ Z)) = excMod θ (𝓛.emb 0 X) (𝓛.emb 0 Z)

@[simp] theorem id_const : (End.id L S).const = .id _ := SitedFieldEmbedding.ext fun _ _ _ => S.const.incl.eq_iff.1 (by simp)

theorem acts_id : (End.id L S).Acts 𝒢 𝓛 (.id E) 1 := ⟨id, fun _ => by rw [id_const]; rfl, fun _ => rfl, by simp, by simp⟩

variable {𝒢 𝓛}

theorem acts_turn [Q.HasMembers Y] [Q.Reciprocity] [Q.Rationals] [Q.Taylor] (con : Concrete 𝒢 𝓛 c) (l : (a : ℝ) ≤ 1) : ∃ μ, (turn Θ S a).Acts 𝒢 𝓛 μ a := by
  have eq {ι : Type} [Finite ι] {A : Posn → L.Sub ι} (f : Q.IsFn₂ A) : (turn Θ S a).op A = Square.scale Θ (posn a.log) (posn a.log) (mirror Θ A) := by
    ext t : 1; simp [Square.scale, mirror, Θ.tr_tr _ _ (f.mem _)]
  have fn {ι : Type} [Finite ι] {A : Posn → L.Sub ι} (f : Q.IsFn₂ A) : Q.IsFn₂ ((turn Θ S a).op A) := eq f ▸ f.mirror.scale _ _
  obtain ⟨μ, h⟩ := Arithmetic.ArithmeticSynthesis.exists_of_rel (K := E) (Ω := E) (fun X Z => ∃ A, Stands 𝒢 A X ∧ Stands 𝒢 ((turn Θ S a).op A) Z)
    (fun _ _ X => let ⟨A, h⟩ := exists_stands 𝒢 X; ⟨_, A, h, fn h.1, rfl⟩)
    (fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, h.inf h', by simpa only [PHom.map_inf _ (h.1.mem _) (h'.1.mem _)] using k.inf k'⟩)
    (fun m _ _ ⟨_, h, k⟩ => ⟨_, h.map m, by simpa only [PHom.map_map _ _ (h.1.mem _)] using k.map m⟩)
    (fun m _ _ ⟨_, h, k⟩ => ⟨_, h.comap m, by simpa only [PHom.map_comap _ _ (h.1.mem _)] using k.comap m⟩)
    (fun g _ _ ⟨_, h, k⟩ => ⟨_, h.copy g, by simpa only [PartialFieldEmb.map_perm _ _ (h.1.mem _)] using k.copy g⟩)
    fun ⟨A, h, k⟩ => tendsto_nhds_unique (con.stands.rk k) <| (h.2 ▸ (𝒢.tendsto_rk h.1.mirror).mono_left Posn.atTop_le_cocompact).congr fun t => by
      simp only [mirror, (Θ.tr _).rk_eq (h.1.mem _)]
  have stands {ι : Type} [Finite ι] {A} {X : E.Sub ι} (s : Stands 𝒢 A X) : Stands 𝒢 ((turn Θ S a).op A) (μ X) := ⟨fn s.1, (h ⟨_, s, fn s.1, rfl⟩).symm⟩
  have neutral {ι : Type} [Finite ι] {Z : L.Sub ι} (n : Neutral Z) : μ (𝒢.germ fun _ => Z) = 𝒢.germ fun _ => Z :=
    have s : Stands 𝒢 (fun _ => Z) (𝒢.germ fun _ => Z) := ⟨.const (Θ.neutral_mem n), congrArg _ (funext fun t => Θ.tr_neutral t n)⟩
    h ⟨_, s, by simpa only [Θ.tr_neutral _ n]⟩
  refine ⟨μ, stands, fun C => ?_, fun n => let ⟨_, n, e⟩ := 𝒢.neutral_iff.1 (con.sizes ▸ n); e ▸ neutral n, ⟨a.pos, l⟩, fun X Z θ p => ?_⟩
  · rw [← S.const.toLin_incl C]
    refine R.ext_const ((μ.comp j).compPartialFieldEmb S.const.toLin) ((j.comp (turn Θ S a).const).compPartialFieldEmb S.const.toLin) (fun X b => ?_) (fun g m e => ?_) (S.const.incl_mem C)
    all_goals
      have k {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : S.const X) : (turn Θ S a).const (S.const.toLin X) = S.const.toLin ((turn Θ S a).emb X) := by
        rw [← S.const.incl_toLin c, ← Symmetry.incl_const]; simp only [SubField.toLin_incl]
      simp only [SitedFieldEmbedding.compPartialFieldEmb_apply, SitedFieldEmbedding.comp_apply]
    · rw [k (R.base_le b)]; simp only [SitedFieldEmbedding.comp_apply, R.mirror_base b, R.act_base _ b, 𝒢.j_base b, neutral (R.neutral b)]
    rw [k (S.const_value ..), show (turn Θ S a).emb (S.value g m e) = S.value (g * fricke) (m.mirror * .ofLegs a a) (-e) by simp [S.act_value],
      𝒢.j_value ⟨g, e⟩, 𝒢.j_value ⟨_, -e⟩]
    have f := HasMembers.isFn (Q := Q) (Y := Y)
    refine h ⟨_, stands_mirror 𝒢 (f ..), ?_⟩
    convert stands_mirror 𝒢 (f ..) using 1
    rw [eq (f ..).mirror]; simp [HasMembers.mirror_fn Y _ _ Q, HasMembers.scale_fn Y _ _ Q, Anchor.mirror, -posn_apply]
  have k {ι : Type} [Finite ι] {A B} {X Z : E.Sub ι} (x : Stands 𝒢 A X) (z : Stands 𝒢 B Z) {θ} (p : 0 < θ) :
      ValuedField.excMod θ (𝓛.emb 0 X) (𝓛.emb 0 Z) = Q.taylor (θ / c) 0 A B := by
    simpa only [_root_.map_zero, x.2, z.2, mirror_mirror x.1.mem, mirror_mirror z.1.mem, div_mul_cancel₀ _ con.pos.ne'] using con.excMod_emb 0 x.1.mirror z.1.mirror (div_pos p con.pos)
  obtain ⟨⟨A, x⟩, B, z⟩ := And.intro (exists_stands 𝒢 X) (exists_stands 𝒢 Z)
  rw [k x z p, k (stands x) (stands z) (by positivity), eq x.1, eq z.1, mul_div_assoc, show (a : ℝ) = (posn a.log).1.exp from rfl, Reciprocity.taylor_scale _ _ _ x.1.mirror z.1.mirror (div_pos p con.pos)]
  simpa using Reciprocity.taylor_mirror 0 x.1 z.1 (div_pos p con.pos)

end End

theorem exists_values {𝒩 : Net} (h : TendsToType 𝒩.most (fun _ => .refl S.const) (fun x => S.value (𝒩.point x.1 x.2)) S.member) {T : Set Site} {A : Ω.Sub ι}
    (c : T.Countable) (o : On T A) : ∃ a : 𝒩.P → S.const.lin.Sub ι, (∀ x, On T (a x)) ∧
      ∀ 𝓔 : End L S, (𝓔.net 𝒩).Values S j (fn S j (𝓔.emb A)) fun x => j (𝓔.const (a x)) := by
  replace h : TendsToType 𝒩.most (fun _ => S.const.toLin) (fun x m => S.const.toLin (S.value (𝒩.point x.1 x.2) m)) S.member := fun _ _ p m K k =>
    (h p m K k).congr fun x => by rw [← S.const.incl.rk_eq]; simp [-Emb.rk_eq, -Spec.rk_eq, blockOf, S.const.incl_toLin k]
  have (m : Member) : HasLim fun x : 𝒩.P => S.const.toLin (S.value (𝒩.point x.1 x.2) m) := .of_on S.countable fun _ => (Stable.fixedPt (.id _) _).on_value m
  obtain ⟨a, t⟩ := h.exists_values (X := A) (S.generate ▸ trivial)
  obtain ⟨a, t, o⟩ := h.exists_values_on t c o
  refine ⟨a, o, fun 𝓔 => t.transport (j' := (Fun.const E).invOn) (a' := (𝓔.net 𝒩).value S j) (x' := fun m => fn S j (S.member m))
    ((fn S j).comp 𝓔.emb) (j.comp 𝓔.const) tendsto_id (fun C c => ?_) fun m => ?_⟩
  · rw [show (fn S j).comp 𝓔.emb C = _ from 𝓔.fnOver_emb c]
    simpa using Tracks.const (l := 𝒩.most) (j := fun _ => (Fun.const E).invOn) (X := Fun.const E (j (𝓔.const (S.const.toLin C)))) ⟨_, trivial, rfl⟩
  have (g : G) : 𝓔.const (S.const.toLin (S.value g m)) = S.const.toLin (S.value (𝓔.point g) (𝓔.member m)) := S.const.incl.eq_iff.1 (by simp [𝓔.emb_value])
  simp only [SitedFieldEmbedding.comp_apply _ 𝓔.emb, SitedFieldEmbedding.comp_apply j, this, 𝓔.emb_member]
  exact Tracks.gen (B := (𝓔.net 𝒩).value S j) (A := fun m => fn S j (S.member m)) (𝓔.member m)

end RankTwoForms.Same.Near
