import Gln.GaussianModel.Ramanujan.Laminations.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Operators.InfiniteRoot
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Regular
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Pullback

noncomputable section

namespace RamanujanBound

open Filter Variety Covering LeafTransversalData TensorProduct CategoryTheory GrMod

variable {k : Type} [Field k] [PerfectField k] {X Y : Variety k} [X.Projective] [X.Integral] {Γ : Type} [Group Γ] {C : X.Covering Γ} [C.Small]
  {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] (E : C.Coordinates 𝒞) (p : ℕ) [Fact p.Prime] [CharP k p]
  (sm : X.SmoothAlong C.I) {c : X.Form} (hc : c.val ∉ X.torsion X.A) {T : C.Piece} {J : Ideal X.A} [X.Homog J]

namespace Variety.Covering.Coordinates

theorem exists_isRoot (B : 𝒞) (sm : X.SmoothAlong C.I) (hc : c.val ∉ X.torsion X.A) :
    ∃ ψ, (words E.U (c.deg - E.deg) p).IsRoot (C.mapGerms (letter X E.U) (E.e B)) c ψ :=
  Words.exists_isRoot sm _ (E.e_mem B) hc (add_sub_cancel ..)

abbrev operators : C.Operators 𝒞 where
  toAlg := (words E.U (c.deg - E.deg) p).toAlg
  resolvable := Words.resolvable _
  flat := Words.flatOn _ sm
  colour B := (E.exists_isRoot p B sm hc).choose
  colour_mem B := (E.exists_isRoot p B sm hc).choose_spec.mem sm (E.e_mem B) hc (add_sub_cancel ..)
  colour_shift γ B := .symm <| (E.exists_isRoot p B sm hc).choose_spec.unique sm (E.e_mem B) hc (add_sub_cancel ..) fun x ε J _ s z F f h =>
    (E.exists_isRoot p (γ • B) sm hc).choose_spec x (γ * ε) J s z F f (by rw [← E.e_shift γ B] at h; exact h)

theorem isRoot_colour (B : 𝒞) : (words E.U (c.deg - E.deg) p).IsRoot (C.mapGerms (letter X E.U) (E.e B)) c ((E.operators p sm hc).colour B) :=
  (E.exists_isRoot p B sm hc).choose_spec

theorem exists_colour (base : X.zeros J ⊆ T.base) : ∃ N : ℕ, ∀ s : X.Form, s.val ∈ X.irr ^ N → ∀ B, ∃ (z : _) (v : ℕ → X.A ⊗[k] E.U),
    (words E.U (c.deg - E.deg) p).IsFrac z s.deg c (fun e => letter X E.U (v e)) ∧ (∀ e, v e ∈ X.constDeg E.U (p ^ e • s.deg + E.deg)) ∧
      (∀ e, s.val ^ p ^ e • E.e B - C.toGerms (v e) ∈ C.vanish _ T (J.map (X.frobenius p e).ring)) ∧
      s.val • (E.operators p sm hc).colour B - C.toGerms z ∈ C.vanish _ T J := by
  refine (LeafTransversalData.exists_numerators (U := E.U) p sm base E.deg).imp fun N H s hs B => ?_
  choose v mem h using H s hs _ (E.e_mem B)
  obtain ⟨z, f⟩ := (words E.U (c.deg - E.deg) p).exists_letters hc (add_sub_cancel ..) mem
  exact ⟨z, v, f, mem, h, mem_vanish.2 fun x γ m => E.isRoot_colour p sm hc B x γ J s z _ f (.of_vanish m h)⟩

end Variety.Covering.Coordinates

namespace LeafTransversalData.Levels

variable {E p} {f : Variety.Map Y X} {D : ℕ → Type} [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)]
  (L : Levels f E.U (c.deg - E.deg) p D) (φ : ∀ e, (L.level e).sheaf 0 ⟶ (L.level e).sheaf 0) (t : Y.Form)

def ActsAs (e : ℕ) (s : X.A) (v : X.A ⊗[k] E.U) : Prop := ∀ b w,
  (L.level e).std t.val ((L.level e).word v ((L.level e).incl 0 b w)) =
    (L.level e).std t.val ((L.level e).root (c.val * s ^ p ^ e) ((L.level e).incl 0 b ((FreydMitchellEmbedding (D e)).map ((φ e).app b) w)))

omit [PerfectField k] [X.Projective] [C.Small] in
theorem smul_action {s : X.Form} {z} {v : ℕ → X.A ⊗[k] E.U} (fr : (words E.U (c.deg - E.deg) p).IsFrac z s.deg c fun e => letter X E.U (v e))
    (h : ∀ e, L.ActsAs φ t e s.val (v e)) (m) : t.val • L.action.ρ z m = t.val • f.ring s.val • (L.map L φ).el m := by
  induction m using mod_induction with
  | add m n hm hn => simp only [map_add, smul_add, hm, hn]
  | of b m =>
  suffices L.action.act b (f.deg s.deg + b) z ≫ (L.sheaf 0).act _ (t.deg + (f.deg s.deg + b)) t.val =
      (L.map L φ).app b ≫ (L.sheaf 0).act _ (f.deg s.deg + b) (f.ring s.val) ≫ (L.sheaf 0).act _ _ t.val by
    rw [← L.action.of_act fr.mem rfl, modMap_of, smul_of _ _ (f.map_mem s.mem) rfl, smul_of _ _ t.mem rfl, smul_of _ _ t.mem rfl,
      ← ModuleCat.comp_apply, ← Functor.map_comp, this, Functor.map_comp, Functor.map_comp]; rfl
  have ht : t.val ∈ Y.deg (t.deg + (f.deg s.deg + b) - (f.deg s.deg + b)) := by simpa using t.mem
  have := L.isIso_root fr.ne
  obtain ⟨r, k⟩ := exists_gives (L := L) (g := c.deg) fun e w => (L.level e).std_mem _ w ht
  obtain ⟨u, hu, e⟩ := (gives_word (L := L) (b := b) fr rfl).comp k
  obtain ⟨u', hu', e'⟩ := (L.gives_act (b := b) (b' := f.deg s.deg + b) (by simpa using f.map_mem s.mem)).comp ((L.gives_root c _).comp k)
  rw [← cancel_mono (L.root c _), Category.assoc, Category.assoc, Category.assoc,
    ((L.gives_act ht).comp (L.gives_root c _)).unique ((L.gives_root c _).comp k) fun e => ((L.level e).std_root ..).symm,
    ← Category.assoc _ _ r, ← e, ← e', map_app, lim_comp]
  exact congrArg _ (funext fun e => Level.hom_ext fun w => by simpa [hu e _, hu' e _, Level.root_pow, -map_pow] using h e b w)

theorem colour_eq (flat : f.FlatOn .univ) {y : Y.Point} {γ : Γ} (a : T.Around (f.pt y) γ) (base : X.zeros J ⊆ T.base) (ht : t.val ∉ y.ideal) (B : 𝒞)
    (h : ∀ e (s : X.Form), ∀ v ∈ X.constDeg E.U (p ^ e • s.deg + E.deg),
      s.val ^ p ^ e • E.e B - C.toGerms v ∈ C.vanish _ T (J.map (X.frobenius p e).ring) → L.ActsAs φ t e s.val v) (m n) :
    (C.comap f).mapGerms (L.action.comap.eval m) (((E.operators p sm hc).comap f flat).colour B) y n γ = 1 ⊗ₜ (L.map L φ).el m := by
  by_cases hy : y ∈ (C.comap f).Z
  swap; · exact germ_subsingleton hy ..
  obtain ⟨J', _, base', -, u, hu, l⟩ := a.exists_ideal n
  obtain ⟨N, H⟩ := E.exists_colour p sm hc (T := T) (J := J ⊓ J') fun x h => (x.isPrime.inf_le.1 h).elim (base ·) (base' ·)
  obtain ⟨s, i, hs⟩ := exists_form (f.pt y).relevant
  obtain ⟨z, v, fr, mem, k, e⟩ := H (s ^ N) (Ideal.pow_mem_pow i N) B
  have key := mem_vanish.1 (mapGerms_mem_vanish (L.action.comap.eval m)
    ((C.arrow f).pull_mem_vanish (Alg.toComap _ f) (U := T.comap f) (fun _ _ => id) e)) y γ (a.comap.mem hy) n
  have zero : (J ⊓ J').map f.ring ≤ (⊤ : Submodule Y.A (y.Germ ((C.comap f).I ^ n) ⊗[Y.A] (L.sheaf 0).el)).annihilator :=
    Ideal.map_le_iff_le_comap.2 fun b hb => Submodule.mem_annihilator.2 fun w _ => by
      rw [← Point.germ_cancel (s := f.form u) (mt (f.mem_pt u.mem).2 hu), smul_zero, ← mul_smul]
      exact Point.smul_germ (by simpa [Ideal.map_pow] using Ideal.mem_map_of_mem f.ring (l b hb.2)) _
  rw [Submodule.le_annihilator_iff.1 zero, map_sub, LinearMap.map_smulₛₗ, Arrow.pull_toGerms, map_sub, map_smul] at key
  rw [← Point.germ_cancel (s := f.form (s ^ N)) (mt (f.mem_pt (s ^ N).mem).2 (mt ((f.pt y).isPrime.mem_of_pow_mem _) hs))]
  refine (sub_eq_zero.1 key).trans ?_
  rw [← Point.germ_cancel ht, mapGerms_toGerms, toGerms_apply, ← tmul_smul, ← tmul_smul, ← tmul_smul, Alg.Action.eval_apply, Alg.Action.comap_toComap,
    L.smul_action φ t fr fun e => h e _ _ (mem e) (vanish_mono le_rfl (Ideal.map_mono inf_le_left) (k e))]
  rfl

end LeafTransversalData.Levels

end RamanujanBound
