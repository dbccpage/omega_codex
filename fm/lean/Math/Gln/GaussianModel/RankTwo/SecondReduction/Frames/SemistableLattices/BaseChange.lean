import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.LatticeFamily
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.SubmodulesOverSubfield
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToSubmodules
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Uniform

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {S T : Set Site}
  {P : SubField K} {r δ θ : ℝ}

theorem stable_of_one_le {J : K.Sub ι} {M} (l : 1 ≤ r) (p : 0 ≤ δ * θ) : Stable T (ball 0) J r δ θ M := fun Y _ _ i => by
  have : M ≲ Y := ⟨_, i⟩
  simp only [ball_smul, twist_zero]
  nlinarith [len_mono_right M (le_sup_left : Y ≤ Y ⊔ sub J), len_nonneg M Y]

theorem Stable.transport {E : Lin} [Tensor E] [Complete E] {k : SubField E} (rich : k.Rich) (all : ⊤ ≤ old k) {e : SitedFieldEmbedding E K} {e' : SitedFieldEmbedding E K'}
    (n : Hall.Neutral k e) (same : ∀ X Y : E.Sub ι, excMod θ (e' X) (e' Y) = excMod θ (e X) (e Y)) {J : E.Sub ι}
    (h : Stable T (ball 0) (e J) r δ θ (ball 0)) (c : T.Countable) (lo : 0 ≤ r) (p : 0 < θ) : Stable T (ball 0) (e' J) r δ θ (ball 0) := by
  have le {K : Lin} [Tensor K] [ValuedField K] : (ball θ : K.Mod ι) ≤ ball 0 := ball_le_ball p.le
  rcases le_total 1 r with hi | hi
  · exact stable_of_one_le hi (by simpa [len_of_le] using h (ball 0) le_rfl (by simp) (by simpa using le))
  have test {K : Lin} [Tensor K] [ValuedField K] (G J : K.Sub ι) :
      len (ball 0) (lat G ⊔ (sub J ⊔ ball θ)) = θ * (excMod θ ⊤ J - excMod θ G J) := by
    rw [excMod, excMod, lat_top, len_eq_of_le_left (lat_le_ball G) (sub J ⊔ ball θ)]; field_simp; ring
  refine fun Y i y l => le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨S, s, o⟩ := Site.exists_large (eventually_on (e' J))
  obtain ⟨G, Q, -, d, -, g, -, rfl, hall⟩ := exists_hall_uniform (K := K) (N := ⊤) rich all (Class.top _) (Class.top _) c s lo (by simpa) (div_pos pos p)
    fun _ : Unit => (J.comap (.snd - .fst) : E.Sub (ι ⊕ ι))
  replace hall := hall e () (ball 0) (ball θ) (sub (e J) ⊔ ball θ) θ n (by simp) (by simp)
    (by rw [sup_comm]; ext; simp [mem_sup, Lin.Sub.Rel, ← eq_sub_iff_add_eq']) p.le (by simp)
  simp only [Lax.map_top, lat_top, smul_ball_eq, twist_zero, ← lat_pow] at hall
  have low := IsPencil.le_hallLen (T := T) (S := ball 0) (X := ball 0) (J := sub (e J) ⊔ ball θ) (r := rk G)
    (c := len (ball 0) (sub (e J) ⊔ ball θ) - δ * θ) ⟨c, by simp only [ball_smul]; within, by simp, by simp⟩ fun Y i w y => by
      have a := h (Y ⊔ ball θ) (sup_le i le) (by sites) (by simp)
      simp only [ball_smul, twist_zero, sup_right_comm Y (ball θ), sup_assoc Y] at a ⊢
      linear_combination a + len_eq_of_le_left i (sub (e J) ⊔ ball θ) + rk G * len_mono_right (ball 0) (le_sup_left : Y ≤ Y ⊔ ball θ)
  have := stable_of_len (G := e' G) (Q := Q) (M := ball 0) (J := e' J) (δ := δ + ε / θ) (θ := θ) c (by simpa) (by simp) (by sites) (by
    have a := test (e (G.pow ι)) (e J)
    rw [← e.map_top, ← same, ← same, e'.map_top, ← test, Lax.map_pow, Lax.map_pow] at a
    rw [twist_ball, add_zero, inf_comm, ← Lax.map_pow, ← lat, sup_assoc]
    linarith [len_eq_of_le_left (lat_le_ball ((e G).pow ι)) (sub (e J) ⊔ ball θ)]) Y i y l
  rwa [e'.rk_eq, add_mul, div_mul_cancel₀ _ p.ne', ← add_assoc] at this

variable {σ : PartialFieldEmb P K'}

theorem stable_map_iff (h : IsValued P) (v : σ.IsValued) {J : K.Sub ι} (j : P J) (c : T.Countable) (lo : 0 ≤ r) (p : 0 < θ) :
    Stable T (ball 0) (σ J) r δ θ (ball 0) ↔ Stable T (ball 0) J r δ θ (ball 0) := by
  obtain ⟨k, l, rich, o, n⟩ := h.const
  obtain ⟨J, rfl⟩ := P.exists_incl j
  let i := P.toLin.restrict l
  let e := σ.after P.incl fun _ _ => P.incl_mem
  have all : ⊤ ≤ old i.range := fun _ _ X _ => by
    simpa using rich.compatible_with_map (k' := i.range) P.toLin l (fun _ _ X m => ⟨X, m, rfl⟩) (P.incl_mem X) (o (P.incl_mem X))
  have n : Hall.Neutral i.range P.incl := by
    rintro ι _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
    change red (P.incl (P.toLin X) ⊔ P.incl (P.toLin Y)) = red (P.incl (P.toLin X)) ⊔ red (P.incl (P.toLin Y))
    rw [P.incl_toLin (l x), P.incl_toLin (l y), n x y]
  have same {ι : Type} [Finite ι] {θ} (p : 0 < θ) (X Y : P.lin.Sub ι) : excMod θ (e X) (e Y) = excMod θ (P.incl X) (P.incl Y) :=
    v.excMod_eq (P.incl_mem X) (P.incl_mem Y)
  refine ⟨fun s => Stable.transport (e := e) (rich.range i) all (fun ι _ X Y x y => ?_) (fun X Y => (same p X Y).symm) s c lo p,
    fun s => s.transport (rich.range i) all n (same p) c lo p⟩
  have a := tendsto_nhds_unique_of_eventuallyEq (tendsto_excMod_zero (e X) (e Y)) (tendsto_excMod_zero (P.incl X) (P.incl Y))
    (eventually_nhdsWithin_of_forall fun _ p => same p X Y)
  rw [exc, exc, ← n x y, ← Hom.map_sup] at a
  refine (eq_of_le_of_rk_le (sup_le (Lax.mono _ le_sup_left) (Lax.mono _ le_sup_right)) ?_).symm
  rw [← Hom.map_sup]
  simp only [red.rk_eq, e.rk_eq, P.incl.rk_eq] at a ⊢
  linarith

theorem exists_presentation (h : IsValued P) {M : K.Mod ι} (m : ModOver P M) (z : core M = ⊥) (c : S.Countable) (o : Lies Sᶜ M) :
    ∃ a : K.Map ι ι, P a.graph ∧ On Sᶜ a.graph ∧ a.act (ball 0) = M := by
  obtain ⟨b, p⟩ := h.exists_basis m (ModOver.span m) (by simp [freeRk, z])
  obtain ⟨C, q, i⟩ := h.exists_compl (ModOver.span m)
  have j := isCompl_of_red i
  have e := act_projAlong (M := ball 0) j (by rw [inf_comm, inf_comm _ (sub C), ← lat, ← lat, ← lat_sup (by simp [i.sup_eq_top, j.sup_eq_top]), j.sup_eq_top, lat_top])
  let a : K.Map ι ι := .ofGraph (b.rel.relComp (projAlong j).graph)
    (top_unique fun x _ => by
      obtain ⟨y, r⟩ := mem_map_fst.1 (b.source.ge (projAlong_mem j x))
      exact mem_map_fst.2 ⟨y, by simpa⟩)
    (by rw [← relImage_bot, relImage_relComp, show (projAlong j).graph.relImage ⊥ = ⊥ from Lin.Map.image_bot .., relImage_bot, b.iso.slack, z])
  have k : a.act (ball 0) = M := by
    conv_rhs => rw [← b.image]
    rw [act_eq_relImage, Lin.Map.graph_ofGraph, Hom.map_relComp, relImage_relComp, ← act_eq_relImage, e]
    ext y
    exact ⟨fun m => by revert m; simp; tauto, fun m => mem_relImage.2 <| (mem_relImage.1 m).imp fun x m =>
      ⟨⟨m.1, (sub.mono b.source.le) (by rw [Hom.map_map]; exact mem_map_fst.2 ⟨y, m.2⟩)⟩, m.2⟩⟩
  have mem : P a.graph := by rw [Lin.Map.graph_ofGraph]; exact P.relComp p (hasMap_projAlong j (ModOver.span m) q)
  clear_value a
  obtain ⟨U, _, u, o⟩ := Lies.exists_countable o
  obtain ⟨g, V, f, -, _, _, off⟩ := exists_perm_fresh u c a.graph
  exact ⟨(perm g).onMap a, by simpa using P.perm_mem g mem, by rw [← Hom.map_graph]; exact On.mono off (by sites), by
    rw [← move_ball g, ← move_act, k, Lies.fixed o f]⟩

structure Presentation (T : Set Site) (B : K.Mod κ) (J : K.Sub (ι × κ)) (X : α → K.Mod ι) where
  Q : Set Site
  π : K.Map (α × κ) Unit
  C : K.Sub Unit
  a : K.Map (α × ι) (α × ι)
  b : K.Map Unit Unit
  packs : Packs T Q π C B J
  countable : (T ∪ Q).Countable
  pos : 0 < exc ⊤ C
  on_a : On (T ∪ Q)ᶜ a.graph
  on_b : On (T ∪ Q) b.graph
  act_a : a.act (ball 0) = .pi X
  act_b : b.act (ball 0) = π.act (B.right α)

variable {B : K.Mod κ} {J : K.Sub (ι × κ)} {X : α → K.Mod ι}

namespace Presentation
variable (p : Presentation T B J X)

def packed : K.Sub (α × ι) := (each p.b _).preimage ((along p.π _).image (J.comap contract))

structure In (P : SubField K) : Prop where
  π : P.HasMap p.π
  C : P p.C
  a : P.HasMap p.a
  b : P.HasMap p.b

theorem In.packed {p : Presentation T B J X} (h : p.In P) (j : P J) : P p.packed := (hasMap_each h.b).preimage ((hasMap_along h.π).image (P.comap j))

theorem lies : Lies (T ∪ p.Q)ᶜ (Lin.Sub.pi X) := p.act_a ▸ Lies.act (lies_ball ..) p.on_a

theorem semistable {M} (s : Stable (T ∪ p.Q) (ball 0) p.packed (exc ⊤ p.C * r) (exc ⊤ p.C * δ) θ M) (m : Lies (T ∪ p.Q)ᶜ M) (lo : 0 ≤ r) (t : 0 ≤ θ) :
    Semistable T B J r δ θ (term M) :=
  have c := Set.countable_union.1 p.countable
  p.packs.semistable (p.act_b ▸ (stable_each p.on_b (lies_ball ..) m).2 s) m c.1 c.2 lo t p.pos

theorem semistable_iff (lo : 0 ≤ r) (t : 0 ≤ θ) :
    Semistable T B J r δ θ X ↔ Stable (T ∪ p.Q) (ball 0) (p.a.preimage p.packed) (exc ⊤ p.C * r) (exc ⊤ p.C * δ) θ (ball 0) := by
  rw [← stable_act p.on_a (lies_ball ..) (lies_ball ..) (mul_nonneg p.pos.le lo) t, p.act_a]
  refine ⟨fun s => (stable_each p.on_b (lies_ball ..) p.lies).1 (p.act_b ▸ p.packs.stable s (fun a => ?_) lo), fun s => by
    simpa using p.semistable s p.lies lo t⟩
  simpa using show Lies (T ∪ p.Q)ᶜ (term (.pi X) a) from Class.map _ p.lies

end Presentation

structure PencilOver (P : SubField K) (T : Set Site) (B : K.Mod κ) (J : K.Sub (ι × κ)) (X : α → K.Mod ι) : Prop where
  countable : T.Countable
  kernel : P J
  base : ModOver P B ∧ Lies T B ∧ B ≲ ball 0
  terms (a) : ModOver P (X a) ∧ Lies Tᶜ (X a) ∧ X a ≲ ball 0

theorem PencilOver.exists_in (d : PencilOver P T B J X) (h : IsValued P) : ∃ p : Presentation T B J X, p.In P := by
  obtain ⟨cT, -, ⟨mB, oB, wB⟩, x⟩ := d
  choose mX oX wX using x
  replace oX : Lies Tᶜ (Lin.Sub.pi X) := Class.pi _ oX
  obtain ⟨S, s, sJ, sX⟩ := Site.exists_large ((eventually_on J).and (eventually_lies (Lin.Sub.pi X)))
  have ex {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) := h.rich_valuedSubfield.exists_between (ι := Unit) (t := t) P.bot P.top le_top (by simpa) (by simpa)
  have n : (0 : ℝ) < Nat.card (α × κ) + 1 := by positivity
  have lt := (div_lt_one n).2 (lt_add_one _)
  obtain ⟨C, mC, -, -, rk⟩ := ex (by positivity) lt.le
  obtain ⟨π, mπ, ker, -⟩ := h.rich_valuedSubfield.exists_map (E := C.pow (α × κ)) (P.pow mC) mC (by rw [rk_pow, rk]; field_simp)
  obtain ⟨g, -, off⟩ := exists_perm_off (cT.union s) (Class.bot _ : On _ (⊥ : K.Sub Unit)) (π.graph.prod C)
  replace ker : ((perm g).onMap π).ker = (perm g C).pow _ := by simpa [Lin.Map.ker] using congr(perm g $ker)
  replace mπ : P.HasMap ((perm g).onMap π) := by simpa [Class.HasMap] using P.perm_mem g mπ
  replace mC := P.perm_mem g mC
  rw [← (perm g).rk_eq] at rk
  rw [Lax.map_prod, Hom.map_graph] at off
  generalize (perm g).onMap π = π, perm g C = C at *
  have ⟨oπ, oC⟩ : On (T ∪ S)ᶜ π.graph ∧ On (T ∪ S)ᶜ C := ⟨by simpa using Class.map _ (f := .fst) off, by simpa using Class.map _ (f := .snd) off⟩
  obtain ⟨b, mb, ob, eb⟩ := exists_presentation (S := S \ T) h (ModOver.act mπ (Class.right _ mB)) (by simp [core_eq_bot wB]) (s.mono fun _ h => h.1)
    (Lies.act (by sites) (show On _ π.graph by sites))
  obtain ⟨Q, q, qπ, qC, qb⟩ := Site.exists_large ((eventually_on π.graph).and ((eventually_on C).and (eventually_on b.graph)))
  have c : (T ∪ Q \ (T ∪ S)).Countable := cT.union (q.mono fun _ h => h.1)
  obtain ⟨a, ma, oa, ea⟩ := exists_presentation h (Class.pi _ mX) (core_eq_bot (by simpa using Within.pi wX)) c (by
    generalize Lin.Sub.pi X = Y at *; sites)
  exact ⟨⟨_, π, C, a, b, ⟨by sites, by sites, by sites, ker, oB, by sites⟩, c, by simpa [excess_of_ge₂, rk] using lt, oa, by sites, ea, eb⟩, mπ, mC, ma, mb⟩

theorem submoduleClass_of_modOver {M : K.Mod ι} : ModOver P M → P.mods M := by
  rintro ⟨_, _, R, r, rfl⟩; exact Class.relImage _ (Class.submoduleClass_sub r) (Class.submoduleClass_ball 0)

theorem lies_mod (v : σ.IsValued) {M : K.Mod ι} (m : P.mods M) : Lies S M → Lies S (v.mod M) :=
  Exists.imp fun _ ⟨a, b, c⟩ => ⟨a, b, fun g f => by rw [← v.mod_move g m, c g f]⟩

theorem PencilOver.semistable_mod_iff (d : PencilOver P T B J X) (h : IsValued P) (v : σ.IsValued) (lo : 0 ≤ r) (t : 0 < θ) :
    Semistable T (v.mod B) (σ J) r δ θ (fun a => v.mod (X a)) ↔ Semistable T B J r δ θ X := by
  obtain ⟨p, i⟩ := d.exists_in h
  have b := submoduleClass_of_modOver d.base.1
  have act {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} (h : P.HasMap a) {M} (m : P.mods M) : v.mod (a.act M) = (σ.onMap a).act (v.mod M) := by
    rw [act_eq_relImage, act_eq_relImage, σ.graph_onMap h]; exact v.mod_eq ((v.sameBallImagePresentation_mod m).relImage h)
  have o {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {S} (h : P.HasMap a) (o : On S a.graph) : On S (σ.onMap a).graph := by
    rw [σ.graph_onMap h]; exact σ.on h o
  let q : Presentation T (v.mod B) (σ J) fun a => v.mod (X a) := ⟨p.Q, σ.onMap p.π, σ p.C, σ.onMap p.a, σ.onMap p.b,
    ⟨p.packs.disjoint, o i.π p.packs.on_map, σ.on i.C p.packs.on_ker, by simpa [Lin.Map.ker, i.π, i.C] using congr(σ $p.packs.ker),
      lies_mod v b p.packs.lies, σ.on d.kernel p.packs.off⟩, p.countable, by simpa [excess_of_ge₂, i.C] using p.pos, o i.a p.on_a, o i.b p.on_b,
    by simpa [act i.a, fun a => submoduleClass_of_modOver (d.terms a).1] using congr(v.mod $p.act_a),
    by simpa [act i.b, act i.π (Class.right _ b), b] using congr(v.mod $p.act_b)⟩
  have j : P (J.comap (contract (α := α))) := P.comap d.kernel
  rw [p.semistable_iff lo t.le, q.semistable_iff lo t.le, ← stable_map_iff h v (i.a.preimage (i.packed d.kernel)) p.countable (mul_nonneg p.pos.le lo) t,
    σ.map_preimage i.a (i.packed d.kernel), Presentation.packed, Presentation.packed, σ.map_preimage (hasMap_each i.b) ((hasMap_along i.π).image j),
    σ.map_image (hasMap_along i.π) j]
  simp [q, each, along, excess_of_ge₂, i.C, d.kernel, i.b, i.π, i.b.right, i.π.right, Class.HasMap.comp]

end RankTwoForms.Integers.Frames
