import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Action
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.ActionExtension

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)
open EvenSiteBaseChange (op_smul_mulVec pad_eq span_pad value)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {𝕋 : EvenSiteBaseChange Y} {a b : Deg H} {D : P → ℝ}
  (A : Ready G 𝕋) (big : X.IsBig H) {s : 𝕋.base.flat.Ring} {β : I → Y.Ring}

local notation "𝐡" => Tests.Space.polar H

include big in
theorem exists_tiny (w : Y.seq β ∈ Y.wideSec D) : ∃ (δ : Tiny) (τ γ : I → Y.Ring), (∀ q, τ q ∈ Y.all.sec (δ.1 q • H.1)) ∧ (∀ q, γ q ∈ Y.all.sec (D + δ.1 q • H.1)) ∧
    IsUnit (Y.seq τ) ∧ Y.seq (τ * β) = Y.seq γ := by
  obtain ⟨δ, h⟩ := Tiny.exists (p := fun q ε => ∃ τ ∈ Y.all.sec (ε • H.1), ∃ γ ∈ Y.all.sec (D + ε • H.1), 1 - ε ≤ ‖Y.fn τ‖ ∧ ‖Y.fn (τ * β q) - Y.fn γ‖ ≤ ε)
    (fun _ => ⟨0, zero_mem _, 0, zero_mem _, by simp, Laurent.rank_le_one _⟩) fun ε p => by
      obtain ⟨τ, γ, x, y, u, e⟩ := Free.exists_left (big.smul p).convex (big.smul p).pos w
      filter_upwards [(tendsto_mk₃ (Y.fn <| τ ·)).eventually_const_le ((sub_lt_self 1 p).trans_eq (isUnit_iff_rank.1 u).symm),
        (mk₃_eq_iff.1 ((map_mul Y.seq ..).trans e)).eventually_le_const p] with q k l using ⟨_, x q, _, y q, k, l⟩
  choose τ x γ y k l using h
  exact ⟨δ, τ, γ, x, y, isUnit_seq k, mk₃_eq_iff.2 (squeeze_zero (fun _ => norm_nonneg _) l δ.2.2)⟩

theorem ev_seq (τ : I → Y.Ring) : ev (Y.seq τ) = Y.seq (Y.toEven <| τ ·) := by simp only [seq_apply, fn_toEven]; exact move_mk₃ ..

theorem ev_mem_wide {w} : w ∈ Y.wideSec D → ev w ∈ Y.wideSec D := .imp (fun e => by rw [e, map_zero]) <| .imp fun V => .imp_right <| .imp_right fun ⟨a, e, t⟩ =>
  ⟨(ev <| a ·), e ▸ (move_mk₃ ..).symm, (hasBasis_nearby V).tendsto_right_iff.2 fun ε p => ((hasBasis_nearby V).tendsto_right_iff.1 t ε p).mono fun _ ⟨_, x, _, y, h⟩ =>
    ⟨_, toEven_mem x, _, toEven_mem y, by simpa only [fn_toEven, ← map_mul, ← map_sub, norm_hom] using h⟩⟩

section
variable {S K L : Type} [Ring S] [OpField K] [OpField L] {sec : (P → ℝ) → AddSubgroup S} {n m : Deg H → ℕ} {R : Rows K G n sec} {W : ∀ a, Matrix (Fin (n a)) (Fin (m a)) K}

theorem Rows.Keeps.one_mul (h : R.Keeps (Mx.img <| W ·)) (c : IsConvex a.1) : R.act a a 1 * W a = W a := mulVec_ext fun v => (mulVec_mulVec ..).symm.trans (h.one c ⟨v, rfl⟩)

theorem Rows.Keeps.change (h : R.Keeps (Mx.img <| W ·)) (ψ : K →+* L) : (R.map ψ).Keeps fun a => Mx.img ((W a).map ψ) := by
  refine ⟨?_, ?_⟩
  · rintro a _ c ⟨v, rfl⟩; rw [Mx.lin_apply, mulVec_mulVec, Rows.map_act, ← Matrix.map_mul, h.one_mul c]
  rintro a b s _ p q m ⟨v, rfl⟩
  obtain ⟨C, e⟩ := (img_le_iff (U := R.act a b s * W a) (V := W b)).1 (by rintro _ ⟨v, rfl⟩; simpa using h.mem p q m ⟨v, rfl⟩)
  exact ⟨C.map ψ *ᵥ v, by simp only [Mx.lin_apply, mulVec_mulVec, Rows.map_act, ← Matrix.map_mul, e]⟩

end

namespace Ready

def terms : Rows 𝕋.base.flat.C G A.n (terms Y) :=
  ⟨A.seqMat, fun m k => .trans (congrArg limitMatrix (funext fun q => A.R.add (m q) (k q))) (limitMatrix_add ..),
    fun g m k => (limitMatrix_mul₂ ..).symm.trans (congrArg limitMatrix (funext fun q => A.R.mul g (m q) (k q))), fun _ h => (congrArg limitMatrix (funext fun _ => A.R.off _ h)).trans (Matrix.ext fun _ _ => map_zero mk₃), fun a _ => A.R.one a⟩

include big

theorem isThick : A.terms.IsThick where
  null {a b β} m z := Mx.rk_eq_zero.1 <| le_antisymm (le_of_forall_pos_le_add fun ε p => by
    by_cases g : G a ∧ G b; swap; rw [A.terms.off _ g, Mx.rk_zero]; positivity
    obtain ⟨η, pos, k⟩ := A.exists_shared big g.1 g.2 p
    refine le_of_tendsto (tendsto_limitMatrix _) (((tendsto_mk₃ (Y.fn <| β ·)).eventually_le_const (u := η) (by rwa [← seq_apply, z, norm_zero])).mono fun q l => ?_)
    rw [zero_add, ← ENNReal.ofReal_le_ofReal_iff p.le, ← Mx.Rk_img]
    exact (Rk.mono_left (le_iSup_of_le ⟨β q, m q, dvd_rfl⟩ le_rfl)).trans (k _ l)) (Mx.rk_nonneg _)
  up {a ε} g p := ((A.upper g p).and self_mem_nhdsWithin).exists.imp fun θ h => ⟨h.2, fun τ m u =>
    (A.rk_le_seqMat u (.of_forall m) h.2 h.1.2 (A.proj_proj a)).trans (add_le_add (Mx.rk_mul_le_left ..) le_rfl)⟩
  down {a ε} g p := ((A.lower g (div_pos p three_pos)).and self_mem_nhdsWithin).exists.imp fun θ h => ⟨h.2, fun τ m u =>
    (A.rk_proj a).trans_le (ge_of_tendsto ((tendsto_limitMatrix _).add_const ε) ((A.le_rk_lower (δ := fun _ => θ) u (div_pos p three_pos)
      (.of_forall fun q => ⟨h.2, m q, h.1⟩)).mono fun _ l => by linarith))⟩

def wideMat := ((A.isThick big).exists_wide big).choose

theorem wideMat_seq (m : ∀ᶠ q in tripleUltrafilter, β q ∈ Y.all.sec ↑(b - a)) : (A.wideMat big).act a b (Y.seq β) = A.seqMat a b β := by
  obtain ⟨γ, k, same, e⟩ := exists_exact m
  exact e ▸ (((A.isThick big).exists_wide big).choose_spec k).trans (limitMatrix_congr (same.mono fun _ => congrArg _))

theorem action_eq {Q x} (k : 𝕋.Cleared H D x) (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (m : s ∈ 𝕋.base.flat.all.sec D) (e : 𝕋.base.flat.fn s = mk₃ x)
    (l : a.1 + D ≤ b.1) {S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C} (fix : A.proj b * S = S) (off : ¬(G a ∧ G b) → S = 0) (h : G b → A.Solves k S) :
    (A.action big).act a b s = S := (em (G a ∧ G b)).symm.elim (fun g => (Rows.off _ _ g).trans (off g).symm) fun g =>
  sub_eq_zero.1 (A.eq_zero k big g.2 (by rw [Matrix.mul_sub, fix, (acts A big g.1 g.2 (𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m)).left])
    fun θ p => by rw [Matrix.mul_sub, h g.2 θ p, A.solves big k g.1 g.2 slow near m e l θ p, sub_self])

theorem wideMat_one : (A.wideMat big).act a a 1 = A.proj a := map_one Y.seq ▸ A.wideMat_seq big (β := 1) (.of_forall fun _ => Y.all.one_mem_sub a)

theorem action_eq_wide {Q x} (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (m : s ∈ 𝕋.base.flat.all.sec D) (e : 𝕋.base.flat.fn s = mk₃ x)
    (same : ∀ᶠ q in tripleUltrafilter, x q = 𝕋.change.hom (Y.fn (β q))) (w : Y.seq β ∈ Y.wideSec D) (l : a.1 + D ≤ b.1) :
    (A.action big).act a b s = (A.wideMat big).act a b (ev (Y.seq β)) := by
  obtain ⟨δ, τ, γ, p, q, unit, eq⟩ := exists_tiny big w
  let k : 𝕋.Cleared H D x := ⟨δ, τ, fun q => [(γ q, 1)], unit, p, fun _ => List.forall_mem_singleton.2 (q _), fun ε z =>
    (((mk₃_eq_iff.1 eq).eventually_le_const z).and same).mono fun q h => ⟨_, h.1, dvd_of_eq (by simp [value, h.2])⟩⟩
  replace w : ev (Y.seq β) ∈ Y.wideSec ↑(b - a) := wideSec_mono (le_sub_iff_add_le'.2 l) (ev_mem_wide w)
  refine A.action_eq big k slow near m e l (wideMat_one A big ▸ (A.wideMat big).one_mul w) (Rows.off _ _) fun g θ z => ?_
  have h := k.eventually_mem big z l
  replace eq := congrArg ev eq
  rw [map_mul, map_mul, ev_seq τ, ev_seq γ] at eq
  rw [Ready.den, ← A.wideMat_seq big (h.mono fun _ h => toEven_mem h.1), (A.wideMat big).mul g w, eq,
    A.wideMat_seq big (h.mono fun _ h => toEven_mem (h.2 (γ _, 1) (List.mem_singleton_self _)))]
  · simp [seqMat, combine, k]
  · rw [add_sub_cancel_left]; exact (mem_wideSec (big.smul z).convex).2 ⟨_, rfl, nearby_sec (k.eventually_den big z)⟩

theorem map_action (good : G a) (m : s ∈ 𝕋.base.flat.all.sec 0) (u : IsUnit (𝕋.base.flat.fn s)) {Z : Submodule 𝕋.base.flat.Cᵐᵒᵖ (Fin (A.n a) → 𝕋.base.flat.C)} (g : Z.FG)
    (fix : ∀ v ∈ Z, A.proj a *ᵥ v = v) (h : ∀ v ∈ Z, (A.action big).act a a s *ᵥ v ∈ Z) : ∀ v ∈ Z, ∃ w ∈ Z, (A.action big).act a a s *ᵥ w = v := by
  obtain ⟨W, e⟩ := (acts A big good good (a := a) (b := a) (by rwa [sub_self])).exists_inv big m u
  exact ((saturated_iff_fg.2 (g.map (Mx.lin _))).eq_of_le (Submodule.map_le_iff_le_comap.2 h) bot_le
    ((Rk.mono (X' := (Z.map _).map (Mx.lin W)) (fun v m => ⟨_, ⟨v, m, rfl⟩, (mulVec_mulVec ..).trans (e ▸ fix v m)⟩) (Submodule.map_bot _).le).trans (Rk.map_le ..))
    (Rk.ne_top _ _)).ge

theorem action_zero : (A.action big).act a b 0 = 0 := by simpa using (A.action big).add (a := a) (b := b) (zero_mem _) (zero_mem _)

theorem action_mul_narrow {τ} (m : s ∈ 𝕋.base.flat.all.sec D) (n : τ ∈ 𝕋.base.flat.all.sec 0) (l : a.1 + D ≤ b.1) :
    (A.action big).act a b s * (A.action big).act a a τ = (A.action big).act a b (s * τ) :=
  (A.action big).mul' (fun h _ => h) (by rwa [sub_self]) (𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m)

theorem action_map (B : Ready G 𝕋) {t : Deg H} {u : ∀ a, Matrix (Fin (B.n (a + t))) (Fin (A.n a)) 𝕋.base.C} (o : ∀ a i j, Lies (range odd) (u a i j))
    (shift : ∀ {a}, G a → G (a + t)) (ga : G a) (gb : G b)
    (h : ∀ {a b : Deg H} {s}, G a → G b → s ∈ Y.all.sec ↑(b - a) → u b * A.R.act a b s = B.R.act (a + t) (b + t) s * u a) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) :
    limitMatrix (fun _ => u b) * (A.action big).act a b s = (B.action big).act (a + t) (b + t) s * limitMatrix fun _ => u a := by
  obtain rfl | ⟨D, Q, q, l, m⟩ := m
  · rw [action_zero, action_zero, Matrix.mul_zero, Matrix.zero_mul]
  have one {a} (g : G a) : limitMatrix (fun _ => u a) * A.proj a = B.proj (a + t) * limitMatrix fun _ => u a := by simp only [proj, ← limitMatrix_mul₂, h g g (Y.all.one_mem_sub a)]
  have up {a b : Deg H} {D} (l : a.1 + D ≤ b.1) : (a + t).1 + D ≤ (b + t).1 := (add_right_comm ..).trans_le (add_le_add l le_rfl)
  have mem {a b : Deg H} {D s} (l : a.1 + D ≤ b.1) (m : s ∈ 𝕋.base.flat.all.sec D) : s ∈ 𝕋.base.flat.all.sec ↑(b - a) := 𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m
  refine 𝕋.induction (p := fun D s => ∀ a b : Deg H, G a → G b → a.1 + D ≤ b.1 →
    limitMatrix (fun _ => u b) * (A.action big).act a b s = (B.action big).act (a + t) (b + t) s * limitMatrix fun _ => u a)
    (fun near m slow e a b ga gb l => ?_) (fun _ m n unit p q a b ga gb l => ?_) q.convex ((Tests.Tower.mem_sec q).2 m) a b ga gb (le_sub_iff_add_le'.1 l)
  · obtain ⟨k⟩ := slow.nonempty_cleared big near
    refine sub_eq_zero.1 (B.eq_zero k big (shift gb) ?_ fun θ p => ?_)
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← one gb, (acts B big (shift ga) (shift gb) (mem (up l) m)).left, Matrix.mul_assoc, (acts A big ga gb (mem l m)).left]
    obtain ⟨v, h⟩ : ∃ v : Matrix (Fin (B.n (b + t + θ • 𝐡))) (Fin (A.n (b + θ • 𝐡))) 𝕋.base.C, ∀ {a : Deg H} {s}, G a → s ∈ Y.all.sec ↑(b + θ • 𝐡 - a) →
        v * A.R.act a (b + θ • 𝐡) s = B.R.act (a + t) (b + t + θ • 𝐡) s * u a := by rw [add_right_comm]; exact ⟨u _, fun g => h g (G.up gb p)⟩
    have den : B.den k (b + t) θ * limitMatrix (fun _ => u b) = limitMatrix (fun _ => v) * A.den k b θ := by
      simp only [Ready.den, seqMat, ← limitMatrix_mul₂]; exact limitMatrix_congr ((k.eventually_mem big p l).mono fun _ m => (h gb (toEven_mem m.1)).symm)
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, den, B.solves big k (shift ga) (shift gb) slow near m e (up l) θ p, Matrix.mul_assoc, A.solves big k ga gb slow near m e l θ p,
      ← limitMatrix_mul₂, ← limitMatrix_mul₂, sub_eq_zero]
    exact limitMatrix_congr ((k.eventually_mem big p l).mono fun _ m => by rw [mul_combine, combine_mul (o a)]; exact combine_congr fun t i => h ga (toEven_mem (m.2 t i)))
  rw [← (acts A big ga gb (mem l m)).right, ← (acts B big (shift ga) (shift gb) (mem (up l) m)).right, Matrix.mul_assoc, ← one ga]
  refine mulVec_ext fun v => ?_
  obtain ⟨w, -, e⟩ := map_action A big ga n unit (Mx.fg_img (A.proj a)) (by rintro _ ⟨v, rfl⟩; simp [proj_proj])
    (fun v _ => ⟨_, (mulVec_mulVec v ..).trans (congrArg (· *ᵥ v) (acts A big ga ga (mem (add_zero a.1).le n)).left)⟩) (A.proj a *ᵥ v) ⟨v, rfl⟩
  simp only [← mulVec_mulVec, ← e]
  simp only [mulVec_mulVec]
  rw [action_mul_narrow A big m n l, q a b ga gb l, p a a ga ga (add_zero _).le, ← Matrix.mul_assoc, action_mul_narrow B big m n (up l)]

variable {A} {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) 𝕋.base.C} (piece : A.R.Keeps (Mx.img <| W ·))
  (right : ∀ ⦃b : Deg H⦄, IsConvex b.1 → G b → ∀ ε > 0, ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (W (b + θ • (convex P).polar H)) ≤ Mx.rk (W b) + ε)

local notation "𝐙" a:max => Mx.img (limitMatrix fun _ => W a)

omit big

theorem limitMatrix_mem {T : I → Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.C} (h : ∀ᶠ q in tripleUltrafilter, ∀ v ∈ Mx.img (W a), T q *ᵥ v ∈ Mx.img (W b)) :
    ∀ v ∈ 𝐙 a, limitMatrix T *ᵥ v ∈ 𝐙 b := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨C, e⟩ := (h.mono fun q h => (img_le_iff (U := T q * W a) (V := W b)).1 (by rintro _ ⟨v, rfl⟩; simpa using h _ ⟨v, rfl⟩)).choice
  exact ⟨limitMatrix C *ᵥ v, by simp only [Mx.lin_apply, mulVec_mulVec, ← limitMatrix_mul₂, limitMatrix_congr e]⟩

include piece

theorem proj_piece (c : IsConvex a.1) : ∀ v ∈ 𝐙 a, A.proj a *ᵥ v = v := by
  rintro _ ⟨v, rfl⟩; simp only [Mx.lin_apply, mulVec_mulVec, proj, ← limitMatrix_mul₂, piece.one_mul c]

include right

theorem mem_of_den (g : G b) (c : IsConvex b.1) {v} (fix : A.proj b *ᵥ v = v) (h : ∀ θ > (0 : ℝ), ∃ τ, IsUnit (Y.seq τ) ∧ (∀ᶠ q in tripleUltrafilter, τ q ∈ Y.all.sec ↑(θ • 𝐡)) ∧
    A.seqMat b (b + θ • 𝐡) τ *ᵥ v ∈ 𝐙 (b + θ • 𝐡)) : v ∈ 𝐙 b := by
  have val (g : Deg H) : Mx.rk (limitMatrix fun _ => W g) = Mx.rk (W g) := tendsto_nhds_unique (tendsto_limitMatrix _) tendsto_const_nhds
  obtain ⟨U, e⟩ := Mx.exists_eq_img ((Mx.fg_img (limitMatrix fun _ => W b)).sup (Submodule.fg_span_singleton v))
  have le {Z} (p : 𝐙 b ≤ Z) (q : v ∈ Z) : Mx.img U ≤ Z := e ▸ sup_le p ((Submodule.span_singleton_le_iff_mem ..).2 q)
  refine ((saturated_iff_fg.2 (Mx.fg_img _)).eq_of_le (le_sup_left.trans e.le) bot_le ?_ (Rk.ne_top _ _)).ge (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  rw [Mx.Rk_img, Mx.Rk_img, val b]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨θ, near, ⟨-, thin⟩, pos⟩ := ((right c g _ (half_pos p)).and_eventually ((A.upper g (half_pos p)).and self_mem_nhdsWithin)).exists
  obtain ⟨τ, u, m, k⟩ := h θ pos
  have c' := isConvex_add c (le_of_lt pos) rfl
  have a := A.rk_le_seqMat u m pos thin (Z := U) (mulVec_ext fun w => (mulVec_mulVec ..).symm.trans
    (le (Z := (Mx.lin (A.proj b)).eqLocus .id) (proj_piece piece c) fix ⟨w, rfl⟩))
  have o := Mx.rk_le_of_le_map (b := A.seqMat b (b + θ • 𝐡) τ * U) (a := limitMatrix fun _ => W (b + θ • 𝐡)) .id (by
    rw [Submodule.map_id, Mx.img_mul, Submodule.map_le_iff_le_comap]; exact le (limitMatrix_mem (m.mono fun _ m _ => piece.mem c c' (mem_step m b))) k)
  linarith [val (b + θ • 𝐡)]

include big

theorem keeps_wide : (A.wideMat big).Keeps fun a => 𝐙 a := ⟨fun c m => by rw [wideMat_one, proj_piece piece c _ m], fun {a b s v} p q m k =>
  (em (G b)).symm.elim (fun g => by rw [Rows.off _ _ (g ·.2), zero_mulVec]; exact zero_mem _) fun g =>
  mem_of_den piece right g q (by rw [mulVec_mulVec, ← wideMat_one A big, (A.wideMat big).one_mul m]) fun θ z => by
    obtain ⟨ρ, β, mρ, mβ, u, e⟩ := Free.exists_left (big.smul z).convex (big.smul z).pos m
    replace mβ q : β q ∈ Y.all.sec ↑(b + θ • 𝐡 - a) := by rw [add_sub_right_comm]; exact mβ q
    refine ⟨ρ, u, .of_forall mρ, ?_⟩
    rw [mulVec_mulVec, ← A.wideMat_seq big (.of_forall fun q => mem_step (u := θ • 𝐡) (mρ q) b), (A.wideMat big).mul g m, e, A.wideMat_seq big (.of_forall mβ)]
    · exact limitMatrix_mem (.of_forall fun _ _ => piece.mem p (isConvex_add q z.le rfl) (mβ _)) v k
    · rw [add_sub_cancel_left]; exact Free.seq_mem (g := θ • 𝐡) mρ (big.smul z).convex⟩

theorem action_mem (o : ∀ a i j, Lies (range odd) (W a i j)) (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) :
    ∀ v ∈ 𝐙 a, (A.action big).act a b s *ᵥ v ∈ 𝐙 b := by
  by_cases g : G a ∧ G b; swap; simp [Rows.off _ _ g]
  obtain rfl | ⟨D, Q, near, l, m⟩ := m
  · simp [action_zero]
  refine 𝕋.induction (p := fun D s => ∀ a b : Deg H, G a → G b → IsConvex a.1 → IsConvex b.1 → a.1 + D ≤ b.1 → ∀ v ∈ 𝐙 a, (A.action big).act a b s *ᵥ v ∈ 𝐙 b)
    (fun near m slow e a b ga gb p q l v i => ?_) (fun _ m n u h k a b ga gb p q l v i => ?_) near.convex ((Tests.Tower.mem_sec near).2 m) a b g.1 g.2 p q (le_sub_iff_add_le'.1 l)
  · obtain ⟨k⟩ := slow.nonempty_cleared big near
    refine mem_of_den piece right gb q (by rw [mulVec_mulVec, (acts A big ga gb (𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m)).left]) fun θ z =>
      ⟨_, isUnit_toEven k.unit, k.eventually_den big z, ?_⟩
    rw [mulVec_mulVec, ← Ready.den, A.solves big k ga gb slow near m e l θ z]
    refine limitMatrix_mem ((k.eventually_mem big z l).mono fun _ h => ?_) v i
    rintro _ ⟨w, rfl⟩
    refine List.sum_induction (· *ᵥ W a *ᵥ w ∈ Mx.img (W _)) (fun _ _ x y => by rw [add_mulVec]; exact add_mem x y) (by simp) (List.forall_mem_map.2 fun t m => ?_)
    refine (congrArg (· ∈ Mx.img (W _)) ?_).mpr (piece.mem p (isConvex_add q z.le rfl) (toEven_mem (h.2 t m)) ⟨_, odd_mulVec (o a) (ev t.2) w⟩)
    ext; simp only [mulVec, dotProduct, Matrix.smul_apply, op_smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  obtain ⟨w, j, rfl⟩ := map_action A big ga n u (Mx.fg_img _) (proj_piece piece p) (h a a ga ga p p (add_zero _).le) v i
  rw [mulVec_mulVec, action_mul_narrow A big m n l]; exact k a b ga gb p q l w j

end Ready

end FormsAsCovers.Summit.Weak
