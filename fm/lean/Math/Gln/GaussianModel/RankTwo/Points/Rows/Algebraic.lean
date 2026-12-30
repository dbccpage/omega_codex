import Gln.GaussianModel.RankTwo.Points.Rows.Formula
import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices
import Gln.GaussianModel.RankTwo.Points.Values.Products
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Representatives

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Finset Lattices Rows Lin.Sub
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {ι : Type} [Finite ι] {l l' : Filter F.Pt}
  {B B' : F.Pt → F.K.Sub ι} {d d' : ℝ}

namespace Algebraic
variable (h : F.Algebraic l B d)
include h

theorem mono (f : l' ≤ l) (le : d ≤ d') : F.Algebraic l' B d' := fun Λ p δ o => (h Λ p δ o).imp fun _ k => ⟨k.1, k.2.1.mono (by simpa), f k.2.2⟩

theorem congr (e : ∀ᶠ z in l, B z = B' z) : F.Algebraic l B' d := fun Λ p δ o => (h Λ p δ o).imp fun _ k => ⟨k.1, k.2.1, (k.2.2.and e).mono fun _ h => h.2 ▸ h.1⟩

theorem perm (g) : F.Algebraic l (fun z => perm g (B z)) d := fun Λ p δ o =>
  let ⟨A, a, t, n⟩ := h Λ p δ o
  have := a.hasLim
  ⟨_, a.perm g, t.perm g, by simpa [valueOf] using n⟩

variable [IsRich L]

theorem image {φ : F.K.Map ι ι} (i : φ.ker = ⊥) : F.Algebraic l (fun z => φ.image (B z)) d := fun Λ p δ o => by
  obtain ⟨A, a, t, n⟩ := h Λ p _ (half_pos o)
  obtain ⟨ψ, _, e⟩ := F.limit.exists_lim_map φ
  have := a.hasLim
  refine ⟨_, a.relImage fun i => (ψ i).graph, t.relImage (fun i => (F.p i).2.pos) p.le (by linarith) _, n.mono fun z n => ?_⟩
  rw [valueOf, F.limit.lim_relImage_of_iso (by simp) (by rw [e, ← i, ← relPreimage_bot]; rfl) (by simp [e]), e]
  exact (φ.dist_image_le ..).trans (n.trans (half_le_self o.le))

end Algebraic

variable {N : F.K.Sub Unit} {A : F.Pt → F.K.Sub Unit} {X M : Samp F.K F.Pt}

theorem algebraic_samp_kernel_iff [HasLim A] : F.Algebraic l (sampledSystem₂ N A).kernel d ↔ F.Algebraic l (N ⊓ A ·) d := by
  obtain ⟨g, -, e⟩ := Samp.exists_perm N A
  exact e ▸ ⟨fun h => by simpa using h.perm g⁻¹, (·.perm g)⟩

theorem Algebraic.iso [IsRich L] (h : F.Algebraic l X.kernel d) (i : X.Iso M) : F.Algebraic l M.kernel d := by
  obtain ⟨N, N', A, R, _, r, rfl, rfl⟩ := i
  obtain ⟨C, -, c⟩ := rich_top.exists_isCompl (le_baseConstantPart (X := N) trivial)
  obtain ⟨C', -, c'⟩ := rich_top.exists_isCompl (le_baseConstantPart (X := N') trivial)
  obtain ⟨T, -, t⟩ := rich_top.exists_graphIso (E := C) (F := C') trivial trivial trivial trivial bot_le bot_le (by
    have a := rk_sup_add_inf N C; have b := rk_sup_add_inf N' C'
    rw [c.sup_eq_top, c.inf_eq_bot] at a; rw [c'.sup_eq_top, c'.inf_eq_bot] at b; linarith [r.rk_sub])
  have a : (R ⊔ T).map .fst = ⊤ := by rw [Lin.Sub.map_sup, r.source, t.source, c.sup_eq_top]
  have b : (R ⊔ T).map .snd = ⊤ := by rw [Lin.Sub.map_sup, r.target, t.target, c'.sup_eq_top]
  let φ : F.K.Map Unit Unit := .ofGraph _ a (bot_unique fun y m => by
    obtain ⟨u, hu, v, hv, e⟩ := Lin.Sub.mem_sup.1 (Lin.Sub.mem_comap.1 m)
    have x : u ∘ .inl = -v ∘ .inl := funext fun i => eq_neg_of_add_eq_zero_left (by simpa using congrFun e (.inl i))
    have z : u ∘ .inl = 0 := Lin.Sub.mem_bot.1 (c.inf_eq_bot.le 
      (Lin.Sub.mem_inf.2 ⟨r.source.le ⟨u, hu, by simp; rfl⟩, x ▸ neg_mem (t.source.le ⟨v, hv, by simp; rfl⟩)⟩))
    have k {R : F.K.Sub _} {u} (s : R.comap .inr = ⊥) (m : u ∈ R) (z : u ∘ Sum.inl (α := Unit) = 0) (i : Unit) : u (.inr i) = 0 :=
      congrFun (Lin.Sub.mem_bot.1 (s.le (x := u ∘ .inr) (Lin.Sub.mem_comap.2 (by convert m; ext (j | j); exacts [(congrFun z j).symm, by simp])))) i
    exact Lin.Sub.mem_bot.2 (funext fun i => by simpa [k r.slack hu z, k t.slack hv (neg_eq_zero.1 (x ▸ z))] using (congrFun e (.inr i)).symm))
  refine algebraic_samp_kernel_iff.2 (((algebraic_samp_kernel_iff.1 h).image (φ := φ) ?_).congr (.of_forall fun z => ?_))
  · simpa [Lin.Map.range, Lin.Map.image, φ, relImage_top, b] using φ.rk_ker_add_range
  have k {x y} (m : R.Rel x y) : φ x = y := Lin.Map.rel_graph.1 (by rw [Lin.Map.graph_ofGraph]; exact le_sup_left (a := R) m)
  rw [inf_of_le_right r.relImage_le]; ext y
  simp only [Lin.Map.mem_image, mem_relImage, Lin.Sub.mem_inf, r.mem_source]; grind

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K}

variable (F R) in
abbrev trueValue (e : R.Expr ι) : F.Pt → F.K.Sub ι := F.valueOf (formula (F.p ·) R e)

instance (e : R.Expr ι) (z : F.Pt) : HasLim fun i => e.eval R.emb.toPHom (allCopies (Y.letter (far (F.p i) (z i)))) := by
  have (x : Letter) : HasLim fun i => Y.letter (far (F.p i) (z i)) x := .of_on Y.countable fun _ => Y.on _
  unfold Expr.eval allCopies Lin.Sub.relImage; infer_instance

theorem trueValue_eq (e : R.Expr ι) (z) : F.trueValue R e z = F.limit.lim fun i => e.eval R.emb.toPHom (allCopies (Y.letter (far (F.p i) (z i)))) :=
  have := (isFormula_formula R e F.tendsto).hasLim
  F.limit.lim_congr ((onFar_formula R e F.tendsto).mono fun _ h => h _)

theorem valueOf_member (Y : Rules W) (m z) : F.valueOf (fun i B z => Y.member (Line.direction B ((F.p i).leg, 1) z) m) z = F.value Y z m :=
  have := (IsFormula.member F.tendsto Y m).hasLim
  F.limit.lim_congr ((IsFormula.eventually_fits F.tendsto m).exists.choose_spec.mono fun _ f => onFar_member Y (by simpa using f.ordered) ..)

instance (Y : Rules W) (m) : HasLim (F.value Y · m) := .of_on Y.countable fun _ => F.on_member ..

theorem tendsto_rk_trueValue (e : R.Expr ι) : Tendsto (fun z => rk (F.trueValue R e z)) F.typicalPt (𝓝 (rk (R.generic e))) :=
  F.tendsto_rk_valueOf (isFormula_formula R e F.tendsto) (tendsto_limitRk R e F.tendsto)

theorem algebraic_of_formula {X : Ω.Sub ι} (x : S.Formula X) (t : ∀ Λ ≥ 0, tiltHt Λ (S.line.emb X) ≤ d)
    (h : ∀ δ > 0, ∃ e, dist X (R.generic e) ≤ δ ∧ ∀ᶠ z in l, dist (B z) (F.trueValue R e z) ≤ δ) : F.Algebraic l B d := fun Λ p δ o => by
  have le : ht (S.line.emb X) ≤ d := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨Λ, p, h⟩ := S.le_tilt x ε e
    have := h 1; simp at this; linarith [t Λ p.le]
  obtain ⟨Λ', k, big⟩ := ((eventually_tiltLe R F.tendsto x (half_pos o)).and (eventually_ge_atTop Λ)).exists
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (half_pos o) Λ'
  obtain ⟨e, a, b⟩ := h _ (lt_min e o)
  refine ⟨_, isFormula_formula R e F.tendsto, fun B => (k e B).mono fun _ k => k.mono fun _ k => ?_, b.mono fun _ => (le_inf_iff.1 · |>.2)⟩
  refine (tiltHt_mono (by positivity) (by gcongr) _).trans (k.trans ?_)
  gcongr; nlinarith [a.trans inf_le_left]

variable (R) in
def prodExpr {k} (u : Fin k → Member) : R.Expr Unit := ⟨Fin k, fun i => (Stable.place S i, none, u i), relOfMat (Stable.sumMat _), by simp⟩

variable {k : ℕ} (u : Fin k → Member)

theorem generic_prodExpr : R.generic (prodExpr R u) = Stable.prodKer S u S.member := (relImage_relOfMat ..).trans (Stable.prodKer_eq ..).symm

theorem trueValue_prodExpr (z) : F.trueValue R (prodExpr R u) z = Stable.prodKer S u (F.value Y.toRules z) := by
  have e (P) : (prodExpr R u).eval R.emb.toPHom (allCopies (Y.letter P)) = Stable.prodKer S u (Y.member P) := by
    rw [Stable.prodKer_eq, ← relImage_relOfMat, ← R.emb.toPHom.map_relOfMat]; rfl
  have b : F.limit.lim (fun i => blockOf (Y.member (far (F.p i) (z i))) (Stable.place S) u) = blockOf (F.value Y.toRules z) (Stable.place S) u := by
    simp [blockOf, value, member]
  simp only [trueValue_eq, e, Stable.prodKer_eq, ← b]
  refine F.limit.lim_map_of_rk (X := fun i => blockOf (Y.member (far (F.p i) (z i))) (Stable.place S) u) (.of_forall fun i => ?_)
  rw [b, ← Stable.prodKer_eq, ← Stable.prodKer_eq, Stable.rk_prodKer S u (x := Y.member _) (fun _ => R.sites_eq ▸ Y.on _) fun _ => Y.rk_val _,
    Stable.rk_prodKer S u (x := F.value _ z) (fun _ => R.sites_eq ▸ F.on_member ..) fun _ => F.rk_member ..]

variable (R) in
include R in
theorem algebraic_prodKer : F.Algebraic l (fun z => Stable.prodKer S u (F.value Y.toRules z)) ((1 / 2) ^ k * Member.degree (univ.val.map u) 0) := by
  refine algebraic_of_formula (R := R) (X := Stable.prodKer S u S.member) (Class.finsetSup _ fun _ _ => S.formula_copy _ _) (fun Λ p => ?_) fun δ o =>
    ⟨prodExpr R u, by simp [generic_prodExpr, o.le], by simp [trueValue_prodExpr, o.le]⟩
  have e : S.prod (univ.val.map u) = sys ⊤ (Stable.prodKer S u S.member) := by
    rw [Stable.sys_prodKer S u S.on_member, Members.prod, Multiset.map_map]; rfl
  have := S.tilt_prod (univ.val.map u) 0 p
  rw [e, Height.tilt_sys _ trivial trivial, excess_of_ge₂ le_top, Stable.rk_prodKer S u S.on_member fun _ => S.rk_member] at this
  exact (div_le_iff₀' (by positivity)).1 (by simpa using! this)

theorem exists_prodKer (s : Multiset Member) : ∃ (k : _) (u : Fin k → Member), univ.val.map u = s ∧
    (sampledSystem₂ ⊤ fun z => Stable.prodKer S u (F.value Y.toRules z)) = (F.sample R f).plain s := by
  obtain ⟨k, u, rfl⟩ : ∃ (k : _) (u : Fin k → Member), univ.val.map u = s := ⟨_, s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  exact ⟨k, u, rfl, by rw [Stable.sample_values_lemma2 S u (F.sample R f).on_value, Sample.plain, Multiset.map_map]; rfl⟩

variable (F R f l) in
theorem algebraic_plain (s) : F.Algebraic l ((F.sample R f).plain s).kernel ((1 / 2) ^ s.card * Member.degree s 0) := by
  obtain ⟨k, u, rfl, e⟩ := exists_prodKer (R := R) (f := f) s
  have : HasLim fun z => Stable.prodKer S u (F.value Y.toRules z) := by unfold Stable.prodKer; infer_instance
  rw [← e, algebraic_samp_kernel_iff]; simpa using algebraic_prodKer R u

variable (F R f) in
def Spells (v : Weight F.Pt) (c : Prop) (X : Ω.Sub ι) : Prop :=
  ∃ e, R.generic e = X ∧ (F.sample R f).Values v (fnEmb S f X) (F.trueValue R e) ∧ (c → ∀ P, R.eval e P = R.eval e ⟨1, P.s, P.w, 0⟩)

namespace Embeds
variable (e : F.Embeds R f) {v : Weight F.Pt} {c : Prop}
include e

theorem spells_base {X : Ω.Sub ι} (x : R.base X) : F.Spells R f v c X := by
  obtain ⟨a, h⟩ := Expr.exists_const (fun _ : Equiv.Perm Site × Letter => Unit) (C := R.base.toClass) x
  refine ⟨a, h .., ?_, by simp [Members.Realises.eval, h]⟩
  rw [funext (trueValue_eq a)]; simp only [h]
  have := (F.sample R f).values_of_const v (R.const_eq.ge (R.base.le_adjoin _ x))
  rwa [e.base x] at this

theorem spells_letter (g) {x : Letter} (n : c → x.1 ≠ none) : F.Spells R f v c (perm g (S.letter x)) := by
  obtain ⟨a, h⟩ := Expr.exists_gen R.base.toClass (fun _ : Equiv.Perm Site × Letter => Unit) (g, x)
  refine ⟨a, h .., ?_, fun c P => ?_⟩
  · have (z : F.Pt) : HasLim fun i => Y.letter (far (F.p i) (z i)) x := .of_on Y.countable fun _ => Y.on _
    rw [funext (trueValue_eq a), (fnEmb S f).map_perm]; simp only [h, allCopies, ValuedLimit.lim_perm]
    refine Tracks.copy ?_ g
    obtain ⟨_ | u, m⟩ := x
    · exact (F.sample R f).values_member v m
    · have := (F.sample R f).values_of_const v (S.const_value u.g m (e := u.sheet)); rwa [e.value _ _ u.sheet] at this
  obtain ⟨g, k⟩ := Option.ne_none_iff_exists'.1 (n c)
  simp only [Members.Realises.eval, h, allCopies, Rules.letter, Letter.problem, k, Option.elim]

variable (le : v.ae ≤ F.typicalPt) (type : TendsToType v.ae (fun _ => (Fun.const F.K).invOn) (F.sample R f).value fun m => fnOver S f (S.member m))
include le type

omit e in
theorem values_of_le {a : R.Expr ι} {X} (g : R.generic a = X) (b : (F.sample R f).Values v (fnEmb S f X) B)
    (l : ∀ z, F.trueValue R a z ≤ B z ∨ B z ≤ F.trueValue R a z) : (F.sample R f).Values v (fnEmb S f X) (F.trueValue R a) := b.of_dist <| by
  have := (((tendsto_rk_trueValue a).mono_left le).sub (type.tendsto_rk b)).abs
  rw [g, (fnEmb S f).rk_eq, sub_self, abs_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) this
  obtain l | l := l z <;> simp only [dist_eq_excess_add_excess, excess_eq_zero₂.2 l, excess_of_ge₂ l, zero_add, add_zero]
  exacts [(le_abs_self _).trans_eq (abs_sub_comm ..), le_abs_self _]

theorem exists_expr {T : Type} {x : T → Letter} {X : Ω.Sub ι} (h : R.base.toClass.adjoin (allCopies (S.letter <| x ·)) X) :
    F.Spells R f v (∀ t, (x t).1 ≠ none) X := by
  refine Class.adjoin_induction (p := F.Spells R f v _) h (fun _ => e.spells_base) (fun t => e.spells_letter t.1 (· t.2)) ?_ ?_ ?_
  · rintro ι _ _ _ - - ⟨a, rfl, p, p'⟩ ⟨b, rfl, q, q'⟩
    obtain ⟨c, h⟩ := a.exists_inf b
    refine ⟨c, h .., values_of_le le type (h ..) (by rw [Hom.map_inf]; exact p.inf q) fun z => .inl ?_, fun n P => ?_⟩
    · simp only [trueValue_eq, h]; exact F.limit.lim_inf_le ..
    · simp only [Members.Realises.eval, h] at p' q' ⊢; rw [p' n P, q' n P]
  · rintro ι κ _ _ u _ - ⟨a, rfl, p, p'⟩
    obtain ⟨c, h⟩ := a.exists_map u
    refine ⟨c, h .., values_of_le le type (h ..) (by rw [Hom.map_map]; exact p.map u) fun z => .inr ?_, fun n P => ?_⟩
    · simp only [trueValue_eq, h]; exact F.limit.map_lim_le ..
    · simp only [Members.Realises.eval, h] at p' ⊢; rw [p' n P]
  · rintro ι κ _ _ u _ - ⟨a, rfl, p, p'⟩
    obtain ⟨c, h⟩ := a.exists_comap u
    refine ⟨c, h .., values_of_le le type (h ..) (by rw [Hom.map_comap]; exact p.comap u) fun z => .inl ?_, fun n P => ?_⟩
    · simp only [trueValue_eq, h]; exact F.limit.lim_comap_le ..
    · simp only [Members.Realises.eval, h] at p' ⊢; rw [p' n P]

theorem algebraic_values {X : Ω.Sub ι} (x : S.Formula X) (t : ∀ Λ ≥ 0, tiltHt Λ (S.line.emb X) ≤ d) (b : (F.sample R f).Values v (fnEmb S f X) B) :
    F.Algebraic v.ae B d := algebraic_of_formula x t fun δ o => by
  obtain ⟨Z, z, near⟩ := Class.closure_iff.1 (SubField.adjoin_iff_span.1 (R.generate.ge (X := X) trivial)) δ o
  obtain ⟨a, rfl, h, -⟩ := e.exists_expr le type (x := id) z
  exact ⟨a, near.le, (type.tendsto_dist b h).eventually_le_const (by simpa)⟩

theorem algebraic [IsRich L] {X : Sys Ω} {b : ℝ} (o : X.Over S.const ⊤) (x : S.Formula (X.source ⊓ X.kernel)) (t : ∀ Λ ≥ 0, (S.height 0).tilt X Λ ≤ b)
    (m : (F.sample R f).IsLattice v (sysOver S f X) M) : F.Algebraic v.ae M.kernel (X.rank * b) := by
  obtain ⟨Z, z, i⟩ := m
  rw [sysOver, fnOver_const S f o.source, Sample.evaluates_iff] at z
  obtain ⟨B, _, h, rfl⟩ := z
  refine .iso (algebraic_samp_kernel_iff.2 (e.algebraic_values le type x (fun Λ p => (div_le_iff₀' o.pos).1 (t Λ p)) ?_)) i
  rw [Hom.map_inf]; exact ((F.sample R f).values_of_const v o.source).inf h

end Embeds
end RankTwoForms.Points.Far
