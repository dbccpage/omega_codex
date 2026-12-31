import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PiecewisePolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartCycle

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests Space Sheaves Filter Finset Fibres
open Grand.Limit (Divisors units)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)
open MvPolynomial (X)
variable {P ι : Type} {T : Sheaves P} {Z D u : P → ℝ} {χ χ' t : T.Ob → ℝ} {a b r R : ℝ}

theorem exists_norm_op (ζ : Tests.Poly P) (C : ℕ) (R : (P → ℝ) → ℝ) : ∃ E, ∀ T : Sheaves P, T.C = C → (∀ u ∈ T.Div, T.Dom (R u) u) →
    T.NormLE (MvPolynomial.aeval T.log ζ) E := by
  induction ζ using MvPolynomial.induction_on with
  | C c => exact ⟨_, fun _ _ _ => by rw [MvPolynomial.aeval_C]; exact normLE_const c⟩
  | add _ _ a b => exact ⟨_, fun T e d => by rw [map_add]; exact (a.choose_spec T e d).add (b.choose_spec T e d)⟩
  | mul_X _ u a =>
    obtain ⟨n, p⟩ := price_exists_degreeNormBound_eq_pow C
    refine ⟨a.choose * (2 * max (R u) 1) ^ n, fun T e d => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    refine (a.choose_spec T e d).mul ?_
    by_cases m : u ∈ T.Div
    · exact p T e _ ▸ (normLE_todd_log (le_max_right ..) ((d u m).mono (le_max_left ..))).2
    · simpa [log, shift, m] using (normLE_const (T := T) 0).mono (b := (2 * max (R u) 1) ^ n) (by rw [abs_zero]; positivity)

theorem res_nsmul (e : T.Eff D) (h : T.Additive (T.LiesOn D) t) (n : ℕ) (M) : T.res ((n : ℝ) • D) t M = n * T.res D t M := by
  simpa [Nat.cast_smul_eq_nsmul] using res_sum (G := fun _ => D) (s := range n) (M := M) (fun _ => e)
    (h.mono fun _ m => by rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at m; exact m.of_smul)

theorem res_drop {Q D' M} (q : T.IsThick Q) (e : T.Eff D') (e' : T.Eff (D - D')) (h : T.Additive (fun N => Q N ∧ T.LiesOn D N) t)
    (z : ∀ N, Q N → T.LiesOn (D - D') N → t N = 0) (m : Q M) : T.res D t M = T.res D' t M := by
  simpa [q.res_congr (s := 0) e' z m] using q.res_add (t := t) e e' (by simpa) m

variable [Divisors P] {Ω : Set P}

theorem isTest_point (node : IsNode Ω Z) (unit : u ∈ units P) (pos : 0 ≤ r) (dD : D ∈ (whole P).Div) (pD : 0 ≤ D) (le : D ≤ u ⊔ 0) :
    ∀ᶠ T in (whole P).rich, ∀ ⦃b t⦄, T.IsTest (T.LiesOn Z) b t → (∀ M, T.LiesOn Z M → T.LiesOn (u - r • Z) M → t M = 0) → ∀ R ≥ (1 : ℝ), ∀ N : ℕ,
      T.Dom R ((N : ℝ) • D) → ∀ M, |(N : ℝ) * T.res (D ⊓ r • Z) t M| ≤ T.price R ^ 2 * (b * T.cost 1 ^ 2) * T.mass M := by
  have dZ := node.div; have du := Space.mem_div (unit_convex unit)
  filter_upwards [eventually_div dZ, eventually_div dD, eventually_div (show D ⊓ r • Z ∈ (whole P).Div by divisor), eventually_eff (show u - r • Z ∈ (whole P).Div by divisor),
    eventually_isTest (Z := u ⊔ 0) (cond · (r • Z) (u - r • Z)) (by rintro (_ | _) <;> dsimp only [cond] <;> divisor) (sup_div du (zero_mem _)) le_sup_right
      ⟨_, unit_convex (neg_mem unit), fun p q => by simpa using (show 0 < u p by simpa using q).le⟩ 2 (fun p q => by
        replace q : 0 < u p := by simpa using q
        simp only [Bool.exists_bool, cond, Pi.sup_apply, Pi.sub_apply, Pi.zero_apply]; clear le; grind) one_le_two] with T dZ dD dE eff cut b t h z R one N dom M
  obtain ⟨s, add, e₁, e₂⟩ := T.glue (t' := 0) ⟨dZ, node.nonneg⟩ eff h.1 (by simp [Objects.Additive]) (by rwa [liesOn_sup_zero])
  rw [liesOn_sup_zero] at e₂
  have test := (cut s b h.2 (add.mono fun _ m => m.of_le (r + 1) fun p _ => by
    have : 0 ≤ Z p := node.nonneg p
    have := le_max_left (u p - r * Z p) 0; have := le_max_right (u p - r * Z p) 0
    dsimp; exact max_le (by nlinarith) (by positivity)) (by
      rintro (_ | _) N m
      · simpa [e₂ N (on_right N m)] using mul_nonneg h.2 (T.mass_nonneg N)
      · exact e₁ N (on_right N m).of_smul ▸ h.le (on_right N m).of_smul)).mono fun N (m : T.LiesOn D N) => m.mono fun p _ => le p
  have eE : T.Eff (D ⊓ r • Z) := ⟨dE, le_inf pD (smul_nonneg pos node.nonneg)⟩
  rw [← thick_top.res_congr eE (fun N _ m => e₁ N (on_right N m).of_smul) trivial, ← res_drop thick_top eE ⟨sub_mem dD dE, sub_nonneg.2 inf_le_left⟩
    (test.1.mono fun _ => And.right) (fun N _ m => e₂ N (m.mono fun p => by
      have a := le p; have b := mul_nonneg pos (node.nonneg p); dsimp at a ⊢; clear * - a b; grind)) trivial, ← res_nsmul ⟨dD, pD⟩ test.1]
  exact (thick_top.isTest_res (eff_smul ⟨dD, pD⟩ N.cast_nonneg) (test.mono fun _ m => m.2.of_smul) one dom).le trivial

variable (Z) in
structure Class where
  κ : Type
  [finite : Fintype κ]
  F : κ → P → ℝ
  ζ : κ → Tests.Poly P
  div (x) : F x ∈ (whole P).Div
  cover (p) : 0 < Z p → ∃ x, Z p ≤ F x p

attribute [instance] Class.finite

namespace Class
variable (c c' : Class Z)

def Gives (T : Sheaves P) (χ t : T.Ob → ℝ) : Prop := T.Additive (T.LiesOn Z) t ∧ ∀ x M, T.LiesOn (Z ⊓ c.F x) M → t M = T.op (c.ζ x) χ M

def mul : Class Z := ⟨c.κ × c'.κ, fun x => c.F x.1 ⊓ c'.F x.2, fun x => c.ζ x.1 * c'.ζ x.2, fun _ => inf_div (c.div _) (c'.div _),
  fun p q => let ⟨x, a⟩ := c.cover p q; let ⟨y, b⟩ := c'.cover p q; ⟨(x, y), le_inf a b⟩⟩

variable {c c'} in
theorem Gives.mul (h : c.Gives T χ' t) (k : c'.Gives T χ χ') : (c.mul c').Gives T χ t := ⟨h.1, fun x M m =>
  (h.2 x.1 M ((Within.of_le inf_le_left).liesOn M m)).trans <|
    ((thick_liesOn _).op_congr (k.2 x.2) _ ((Within.of_le inf_le_right).liesOn M m)).trans (congrFun op_mul.symm M)⟩

variable {c} in
theorem Gives.op (g : c.Gives T χ t) (ζ) : c.Gives T (T.op ζ χ) (T.op ζ t) := ⟨(thick_liesOn Z).additive_op g.1 ζ, fun x M m => by
  rw [(thick_liesOn _).op_congr (g.2 x) ζ m, ← op_mul, mul_comm, op_mul]⟩

theorem unique (dZ : Z ∈ (whole P).Div) : ∀ᶠ T in (whole P).rich, ∀ ⦃χ t t'⦄, c.Gives T χ t → c.Gives T χ t' → ∀ M, T.LiesOn Z M → t M = t' M :=
  (Space.eventually_cover c.F dZ c.div 1 (by simpa using c.cover)).mono fun _ k _ _ _ g g' M m =>
    sub_eq_zero.1 (k _ (g.1.sub g'.1) (fun x N m => sub_eq_zero.2 ((g.2 x N m).trans (g'.2 x N m).symm)) M m)

theorem isTest (node : IsNode Ω Z) : ∀ᶠ T in (whole P).rich, ∀ ⦃E a χ t⦄, 0 ≤ E → (∀ x, T.NormLE (MvPolynomial.aeval T.log (c.ζ x)) E) →
    T.IsTest (T.LiesOn Z) a χ → c.Gives T χ t → T.IsTest (T.LiesOn Z) (E * a * T.cost 1 ^ 2) t := by
  refine (eventually_isTest c.F c.div node.div node.nonneg ?_ 1 (by simpa using c.cover) le_rfl).mono fun T cut E a χ t p n h g =>
    cut t _ (mul_nonneg p h.2) g.1 fun x N m => g.2 x N m ▸ (n x (thick_liesOn Z) h).le (on_left N m)
  obtain ⟨u, a, v, b, rfl⟩ := node.out
  exact ⟨_, (whole P).sup_mem (unit_convex (neg_mem a)) (unit_convex (neg_mem b)), fun p q => by dsimp at q ⊢; clear a b node c; grind⟩

theorem exists_poly (dZ : Z ∈ (whole P).Div) (dD : D ∈ (whole P).Div) (pD : 0 ≤ D) (pos : 0 ≤ r) (le : D ≤ r • Z) :
    ∃ ξ, ∀ᶠ T in (whole P).rich, ∀ ⦃χ t⦄, T.Additive (fun _ => True) χ → c.Gives T χ t → ∀ M, T.res D t M = T.op ξ χ M := by
  classical
  suffices ∀ s : Finset c.κ, ∀ D ∈ (whole P).Div, 0 ≤ D → D ≤ r • Z → (∀ p, 0 < D p → ∃ x ∈ s, D p ≤ r * c.F x p) →
      ∃ ξ, ∀ᶠ T in (whole P).rich, ∀ ⦃χ t⦄, T.Additive (fun _ => True) χ → c.Gives T χ t → ∀ M, T.res D t M = T.op ξ χ M from
    this univ D dD pD le fun p q => (c.cover p (pos_of_mul_pos_right (q.trans_le (le p)) pos)).imp fun x l =>
      ⟨mem_univ x, (le p).trans (mul_le_mul_of_nonneg_left l pos)⟩
  clear dD pD le
  intro s
  induction s using Finset.induction with
  | empty =>
    refine fun D _ p _ k => ⟨0, .of_forall fun T χ t _ g M => ?_⟩
    obtain rfl := p.antisymm fun p => by simpa using k p
    simpa using res_sum (ι := Empty) (G := 0) (s := ∅) (t := t) (M := M) nofun (g.1.mono fun _ m => m.mono (by simp))
  | insert x s _ ih =>
    intro D dD pD le k
    have := c.div x
    obtain ⟨E, e⟩ : ∃ E, E = D ⊓ (r • c.F x ⊔ 0) := ⟨_, rfl⟩
    have dE : E ∈ (whole P).Div := by rw [e]; divisor
    have pE : 0 ≤ E := e ▸ le_inf pD le_sup_right
    have lE : E ≤ D := e ▸ inf_le_left
    replace e (p) : E p = min (D p) (max (r * c.F x p) 0) := congrFun e p
    obtain ⟨ξ, h⟩ := ih (D - E) (sub_mem dD dE) (sub_nonneg.2 lE) ((sub_le_self _ pE).trans le) fun p => by
      specialize k p; specialize e p; dsimp; clear * - k e; grind
    refine ⟨ξ + X E * c.ζ x, ?_⟩
    filter_upwards [h, eventually_div dD, eventually_div dE] with T h dD dE χ t add g M
    have := thick_top.res_add (t := t) (M := M) ⟨sub_mem dD dE, sub_nonneg.2 lE⟩ ⟨dE, pE⟩
      (g.1.mono fun _ m => (m.2.mono (D' := r • Z) fun p _ => by simpa using le p).of_smul) trivial
    rw [sub_add_cancel, h add g, thick_top.res_congr ⟨dE, pE⟩ (fun N _ m => g.2 x N (m.of_le r fun p => by
      rw [Pi.inf_apply, mul_min_of_nonneg _ _ pos]; specialize e p; specialize le p; dsimp at le; clear * - e le; grind)) trivial,
      thick_top.res_eq_op ⟨dE, pE⟩ (thick_top.additive_op add _) trivial, ← op_mul] at this
    rwa [map_add]

end Class

variable {d : ℕ} [NeZero d]

theorem inner_liesOn (h : D ∈ (whole P).Div) : ∀ᶠ I in inner Ω Z d, ∀ M, I.T.LiesOn (on Ω D) M ↔ I.S.LiesOn D (I.ι M) :=
  (inner_mem (sup_div h (zero_mem _))).mono fun I m M => by
    rw [← liesOn_sup_zero, ← liesOn_sup_zero (D := D)]; exact I.inside.liesOn m le_sup_right

theorem exists_class (node : IsNode Ω Z) {t : Rule Ω} (h : t ∈ piecewise (Global.space Ω) (on Ω Z) (on Ω Z)) :
    ∃ c : Class Z, ∀ᶠ I in inner Ω Z d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → c.Gives I.S χ (I.extend (t I.T (χ ∘ I.ι))) := by
  obtain ⟨add, κ, _, F, ζ, dF, z, cov⟩ := h
  refine ⟨⟨κ, (up <| F ·), (ζ · |>.rename up), fun _ => up_div _, fun p q => (cov ⟨p, node.mem p q⟩ (by simpa)).imp fun x l => ?_⟩, ?_⟩
  · rwa [inf_idem, ← on_up (dF x).1] at l
  filter_upwards [eventually_inner_of_rich (mem_adds.1 add), eventually_all.2 fun x => eventually_inner_of_rich (mem_zero.1 (z x)), eventually_all.2 fun x => inner_op (dF x).2,
    eventually_all.2 fun x => inner_liesOn (inf_div node.div (up_div (F x)))] with I add z op lies a χ t
  have t' := I.isTest_iff.2 t
  refine ⟨I.additive_iff.1 (by simpa using add _ _ t'), fun x M m => I.forall_iff (p := fun M => I.S.LiesOn _ M → _ = I.S.op _ χ M).2 (fun M m => ?_) M (on_left M m) m⟩
  rw [← lies, show on Ω (Z ⊓ up (F x)) = on Ω Z ⊓ on Ω (up (F x)) from rfl, on_up (dF x).1] at m
  exact (I.extend_apply ..).trans ((sub_eq_zero.1 (z x _ _ t' M m)).trans (congrFun (op x t.1) M).symm)

end FormsAsCovers.Summit.Hecke
