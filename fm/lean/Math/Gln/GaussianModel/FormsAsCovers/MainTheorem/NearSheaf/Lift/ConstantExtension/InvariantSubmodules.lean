import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.SectionMatrix
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.RegularSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.RowUltrapowers

noncomputable section
namespace FormsAsCovers.Summit.Near.EvenSiteBaseChange
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open GaussianFoundations.TestsBoundedBy (odd)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b : Deg H} {D : P → ℝ} (𝕋 : EvenSiteBaseChange Y)
  (A : Shown M) (big : X.IsBig H) {s : 𝕋.base.flat.Ring} {β : I → Y.Ring}

local notation "𝐡" => Tests.Space.polar H

include big

theorem exists_wideMat : ∃ V : Matrices Y.wide 𝕋.base.flat.C A.n,
    ∀ {a b : Deg H} {β : I → Y.Ring}, (∀ᶠ q in tripleUltrafilter, β q ∈ Y.all.sec ↑(b - a)) → V.act a b (Y.seq β) = 𝕋.seqMat A a b β := by
  obtain ⟨V, e⟩ := Over.exists_wide big A.inverts
  obtain ⟨T, val⟩ : ∃ T : Y.flat.C →+* 𝕋.base.flat.C, ∀ a, T (mk₃ a) = mk₃ (𝕋.T ∘ a) :=
    ⟨_, mk₃.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv mk₃_surjective) ⟨mk₃.comp (𝕋.T.compLeft I), fun a (z : _ = _) =>
      norm_eq_zero.1 (tendsto_nhds_unique (tendsto_mk₃ (𝕋.T ∘ a)) (by simpa [z] using tendsto_mk₃ a))⟩⟩
  refine ⟨V.map T.toNonUnitalRingHom, fun {a b β} m => ?_⟩
  obtain ⟨γ, k⟩ := (m.mono fun q m => show ∃ s : Y.all.sec ↑(b - a), s = β q from ⟨⟨_, m⟩, rfl⟩).choice
  rw [Matrices.map_act, show Y.seq β = Y.seq (γ ·) from mk₃_eq_iff.2 (tendsto_const_nhds.congr' (k.mono fun _ e => by simp [e])), e (γ · |>.2)]
  exact (Matrix.ext fun _ _ => val _).trans (limitMatrix_congr (S := ((𝕋.mat A).act a b <| γ ·)) (k.mono fun _ => congrArg _))

def wideMat := (𝕋.exists_wideMat A big).choose

theorem wideMat_seq (m : ∀ᶠ q in tripleUltrafilter, β q ∈ Y.all.sec ↑(b - a)) : (𝕋.wideMat A big).act a b (Y.seq β) = 𝕋.seqMat A a b β := (𝕋.exists_wideMat A big).choose_spec m

variable {𝕋}

theorem Cleared.action_eq {Q x} (k : 𝕋.Cleared H D x) (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (m : s ∈ 𝕋.base.flat.all.sec D) (e : 𝕋.base.flat.fn s = mk₃ x)
    (l : a.1 + D ≤ b.1) {S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C} (fix : 𝕋.proj A b * S = S) (h : k.Solves A S) : (𝕋.action A big).act a b s = S :=
  sub_eq_zero.1 (k.eq_zero A big (by rw [Matrix.mul_sub, fix, (acts A big (𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m)).left])
    fun θ p => by rw [Matrix.mul_sub, h θ p, k.solves A big slow near m e l θ p, sub_self])

theorem wideMat_one : (𝕋.wideMat A big).act a a 1 = 𝕋.proj A a := map_one Y.seq ▸ 𝕋.wideMat_seq A big (β := 1) (.of_forall fun _ => Y.all.one_mem_sub a)

theorem action_eq_wide {Q x} (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (m : s ∈ 𝕋.base.flat.all.sec D) (e : 𝕋.base.flat.fn s = mk₃ x)
    (same : ∀ᶠ q in tripleUltrafilter, x q = 𝕋.change.hom (Y.fn (β q))) (cen : ∀ q, β q ∈ Subring.center _) (w : Y.seq β ∈ Y.wideSec D) (l : a.1 + D ≤ b.1) :
    (𝕋.action A big).act a b s = (𝕋.wideMat A big).act a b (Y.seq β) := by
  obtain ⟨τ, den, γ, fat, eq⟩ := exists_den big w
  obtain ⟨δ, p, q⟩ := (Eventually.and den.fat fat).exists
  rw [← Subring.mem_center_iff.1 (seq_central cen), ← map_mul] at eq
  let k : 𝕋.Cleared H D x := ⟨δ, τ, fun q => [(γ q, 1)], den.unit, by simpa only [zero_add] using p, fun _ => List.forall_mem_singleton.2 (q _), fun ε z =>
    (((mk₃_eq_iff.1 eq).eventually_le_const z).and same).mono fun q h => ⟨_, h.1, dvd_of_eq (by simp [value, h.2])⟩⟩
  replace w : Y.seq β ∈ Y.wide.sec ↑(b - a) := wideSec_mono (le_sub_iff_add_le'.2 l) w
  refine k.action_eq A big slow near m e l (wideMat_one A big ▸ (𝕋.wideMat A big).one_mul w) fun θ z => ?_
  have h := k.eventually_mem big z l
  have even (τ : I → Y.Ring) : ev (Y.seq τ) = Y.seq (Y.toEven <| τ ·) := by simp only [seq_apply, fn_toEven]; exact move_mk₃ ..
  replace eq := congrArg ev eq
  rw [map_mul, map_mul, even, even, even, funext fun q => toEven_central ⟨_, cen q⟩] at eq
  rw [Cleared.den, ← 𝕋.wideMat_seq A big (h.mono fun _ h => toEven_mem h.1), (𝕋.wideMat A big).mul w, eq,
    𝕋.wideMat_seq A big (h.mono fun _ h => toEven_mem (h.2 (γ _, 1) (List.mem_singleton_self _)))]
  · simp [seqMat, combine, k]
  · rw [add_sub_cancel_left]; exact (mem_wideSec (big.smul z).convex).2 ⟨_, rfl, nearby_sec (k.eventually_den big z)⟩

theorem map_action (m : s ∈ 𝕋.base.flat.all.sec 0) (u : IsUnit (𝕋.base.flat.fn s)) {Z : Submodule 𝕋.base.flat.Cᵐᵒᵖ (Fin (A.n a) → 𝕋.base.flat.C)} (g : Z.FG)
    (fix : ∀ v ∈ Z, 𝕋.proj A a *ᵥ v = v) (h : ∀ v ∈ Z, (𝕋.action A big).act a a s *ᵥ v ∈ Z) : ∀ v ∈ Z, ∃ w ∈ Z, (𝕋.action A big).act a a s *ᵥ w = v := by
  obtain ⟨W, e⟩ := (acts A big (a := a) (b := a) (by rwa [sub_self])).exists_inv big m u
  exact ((saturated_iff_fg.2 (g.map (Mx.lin _))).eq_of_le (Submodule.map_le_iff_le_comap.2 h) bot_le
    ((Rk.mono (X' := (Z.map _).map (Mx.lin W)) (fun v m => ⟨_, ⟨v, m, rfl⟩, (mulVec_mulVec ..).trans (e ▸ fix v m)⟩) (Submodule.map_bot _).le).trans (Rk.map_le ..))
    (Rk.ne_top _ _)).ge

theorem action_zero : (𝕋.action A big).act a b 0 = 0 := by simpa using (𝕋.action A big).add (a := a) (b := b) (zero_mem _) (zero_mem _)

theorem action_mul_narrow {τ} (m : s ∈ 𝕋.base.flat.all.sec D) (n : τ ∈ 𝕋.base.flat.all.sec 0) (l : a.1 + D ≤ b.1) :
    (𝕋.action A big).act a b s * (𝕋.action A big).act a a τ = (𝕋.action A big).act a b (s * τ) :=
  (𝕋.action A big).mul (by rwa [sub_self]) (𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m)

theorem action_map (B : Shown N) {t : Deg H} {u : ∀ a, Matrix (Fin (B.n (a + t))) (Fin (A.n a)) 𝕋.base.C} (o : ∀ a i j, Lies (range odd) (u a i j))
    (h : ∀ {a b : Deg H} {s}, s ∈ Y.all.sec ↑(b - a) → u b * (𝕋.mat A).act a b s = (𝕋.mat B).act (a + t) (b + t) s * u a) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) :
    limitMatrix (fun _ => u b) * (𝕋.action A big).act a b s = (𝕋.action B big).act (a + t) (b + t) s * limitMatrix fun _ => u a := by
  obtain rfl | ⟨D, Q, q, l, m⟩ := m
  · rw [action_zero, action_zero, Matrix.mul_zero, Matrix.zero_mul]
  have one a : limitMatrix (fun _ => u a) * 𝕋.proj A a = 𝕋.proj B (a + t) * limitMatrix fun _ => u a := by simp only [proj, ← limitMatrix_mul₂, h (Y.all.one_mem_sub a)]
  have up {a b : Deg H} {D} (l : a.1 + D ≤ b.1) : (a + t).1 + D ≤ (b + t).1 := (add_right_comm ..).trans_le (add_le_add l le_rfl)
  have mem {a b : Deg H} {D s} (l : a.1 + D ≤ b.1) (m : s ∈ 𝕋.base.flat.all.sec D) : s ∈ 𝕋.base.flat.all.sec ↑(b - a) := 𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m
  refine 𝕋.induction (p := fun D s => ∀ a b : Deg H, a.1 + D ≤ b.1 →
    limitMatrix (fun _ => u b) * (𝕋.action A big).act a b s = (𝕋.action B big).act (a + t) (b + t) s * limitMatrix fun _ => u a)
    (fun near m slow e a b l => ?_) (fun _ m n unit p q a b l => ?_) q.convex ((Tests.Tower.mem_sec q).2 m) a b (le_sub_iff_add_le'.1 l)
  · obtain ⟨k⟩ := slow.nonempty_cleared big near
    refine sub_eq_zero.1 (k.eq_zero B big ?_ fun θ p => ?_)
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← one, (acts B big (mem (up l) m)).left, Matrix.mul_assoc, (acts A big (mem l m)).left]
    obtain ⟨v, h⟩ : ∃ v : Matrix (Fin (B.n (b + t + θ • 𝐡))) (Fin (A.n (b + θ • 𝐡))) 𝕋.base.C, ∀ {a : Deg H} {s}, s ∈ Y.all.sec ↑(b + θ • 𝐡 - a) →
        v * (𝕋.mat A).act a (b + θ • 𝐡) s = (𝕋.mat B).act (a + t) (b + t + θ • 𝐡) s * u a := by rw [add_right_comm]; exact ⟨u _, h⟩
    have den : k.den B (b + t) θ * limitMatrix (fun _ => u b) = limitMatrix (fun _ => v) * k.den A b θ := by
      simp only [Cleared.den, seqMat, ← limitMatrix_mul₂]; exact limitMatrix_congr ((k.eventually_mem big p l).mono fun _ m => (h (toEven_mem m.1)).symm)
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, den, k.solves B big slow near m e (up l) θ p, Matrix.mul_assoc, k.solves A big slow near m e l θ p,
      ← limitMatrix_mul₂, ← limitMatrix_mul₂, sub_eq_zero]
    exact limitMatrix_congr ((k.eventually_mem big p l).mono fun _ m => by rw [mul_combine, combine_mul (o a)]; exact combine_congr fun t i => h (toEven_mem (m.2 t i)))
  rw [← (acts A big (mem l m)).right, ← (acts B big (mem (up l) m)).right, Matrix.mul_assoc, ← one]
  refine mulVec_ext fun v => ?_
  obtain ⟨w, -, e⟩ := map_action A big n unit (Mx.fg_img (𝕋.proj A a)) (by rintro _ ⟨v, rfl⟩; simp [proj_proj])
    (fun v _ => ⟨_, (mulVec_mulVec v ..).trans (congrArg (· *ᵥ v) (acts A big (mem (add_zero a.1).le n)).left)⟩) (𝕋.proj A a *ᵥ v) ⟨v, rfl⟩
  simp only [← mulVec_mulVec, ← e]
  simp only [mulVec_mulVec]
  rw [action_mul_narrow A big m n l, q a b l, p a a (add_zero _).le, ← Matrix.mul_assoc, action_mul_narrow B big m n (up l)]

variable {A} {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) 𝕋.base.C} (piece : IsPiece (𝕋.mat A) (Mx.img <| W ·))

local notation "𝐙" a:max => Mx.img (limitMatrix fun _ => W a)

omit big

theorem limitMatrix_mem {T : I → Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.C} (h : ∀ᶠ q in tripleUltrafilter, ∀ v ∈ Mx.img (W a), T q *ᵥ v ∈ Mx.img (W b)) :
    ∀ v ∈ 𝐙 a, limitMatrix T *ᵥ v ∈ 𝐙 b := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨C, e⟩ := (h.mono fun q h => (img_le_iff (U := T q * W a) (V := W b)).1 (by rintro _ ⟨v, rfl⟩; simpa using h _ ⟨v, rfl⟩)).choice
  exact ⟨limitMatrix C *ᵥ v, by simp only [Mx.lin_apply, mulVec_mulVec, ← limitMatrix_mul₂, limitMatrix_congr e]⟩

include piece

theorem proj_piece (c : IsConvex a.1) : ∀ v ∈ 𝐙 a, 𝕋.proj A a *ᵥ v = v := by
  rintro _ ⟨v, rfl⟩; simp only [Mx.lin_apply, mulVec_mulVec, proj, ← limitMatrix_mul₂, (Keeps.img_iff.1 piece.toKeeps).1 a c]

variable [NeZero d]

theorem mem_of_den (c : IsConvex b.1) {v} (fix : 𝕋.proj A b *ᵥ v = v) (h : ∀ θ > (0 : ℝ), ∃ τ, IsUnit (Y.seq τ) ∧ (∀ᶠ q in tripleUltrafilter, τ q ∈ Y.all.sec ↑(θ • 𝐡)) ∧
    𝕋.seqMat A b (b + θ • 𝐡) τ *ᵥ v ∈ 𝐙 (b + θ • 𝐡)) : v ∈ 𝐙 b := by
  let alg := algebraAlong ℚ (twice 𝕋.base.K)
  obtain ⟨χ, val⟩ := piece.exists_hilbert
  replace val (g : Deg H) (c : IsConvex g.1) : Mx.rk (limitMatrix fun _ => W g) = χ g := (tendsto_nhds_unique (tendsto_limitMatrix _) tendsto_const_nhds).trans (val g c).symm
  obtain ⟨U, e⟩ := Mx.exists_eq_img ((Mx.fg_img (limitMatrix fun _ => W b)).sup (Submodule.fg_span_singleton v))
  have le {Z} (p : 𝐙 b ≤ Z) (q : v ∈ Z) : Mx.img U ≤ Z := e ▸ sup_le p ((Submodule.span_singleton_le_iff_mem ..).2 q)
  refine ((saturated_iff_fg.2 (Mx.fg_img _)).eq_of_le (le_sup_left.trans e.le) bot_le ?_ (Rk.ne_top _ _)).ge (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  rw [Mx.Rk_img, Mx.Rk_img, val b c]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨θ, near, thin, pos⟩ := ((exists_small_step χ b 𝐡 (half_pos p)).and_eventually ((A.steady.kernels b _ (half_pos p)).and self_mem_nhdsWithin)).exists
  obtain ⟨τ, u, m, k⟩ := h θ pos
  have c' := isConvex_add c (le_of_lt pos) rfl
  have a := 𝕋.rk_le_seqMat A u m pos thin (Z := U) (mulVec_ext fun w => (mulVec_mulVec ..).symm.trans
    (le (Z := (Mx.lin (𝕋.proj A b)).eqLocus .id) (proj_piece piece c) fix ⟨w, rfl⟩))
  have b := Mx.rk_le_of_le_map (b := 𝕋.seqMat A b (b + θ • 𝐡) τ * U) (a := limitMatrix fun _ => W (b + θ • 𝐡)) .id (by
    rw [Submodule.map_id, Mx.img_mul, Submodule.map_le_iff_le_comap]; exact le (limitMatrix_mem (m.mono fun _ m _ => piece.mem c c' (mem_step m b))) k)
  linarith [val _ c']

include big

theorem keeps_wide : Keeps (𝕋.wideMat A big) fun a => 𝐙 a := ⟨fun c m => by rw [wideMat_one, proj_piece piece c _ m], fun {a b s v} p q m k =>
  mem_of_den piece q (by rw [mulVec_mulVec, ← wideMat_one A big, (𝕋.wideMat A big).one_mul m]) fun θ z => by
    obtain ⟨ρ, β, mρ, mβ, u, e⟩ := Free.exists_left (big.smul z).convex (big.smul z).pos m
    replace mβ q : β q ∈ Y.all.sec ↑(b + θ • 𝐡 - a) := by rw [add_sub_right_comm]; exact mβ q
    refine ⟨ρ, u, .of_forall mρ, ?_⟩
    rw [mulVec_mulVec, ← 𝕋.wideMat_seq A big (.of_forall fun q => mem_step (u := θ • 𝐡) (mρ q) b), (𝕋.wideMat A big).mul m, e, 𝕋.wideMat_seq A big (.of_forall mβ)]
    · exact limitMatrix_mem (.of_forall fun _ _ => piece.mem p (isConvex_add q z.le rfl) (mβ _)) v k
    · rw [add_sub_cancel_left]; exact Free.seq_mem (g := θ • 𝐡) mρ (big.smul z).convex⟩

theorem action_mem (o : ∀ a i j, Lies (range odd) (W a i j)) (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) :
    ∀ v ∈ 𝐙 a, (𝕋.action A big).act a b s *ᵥ v ∈ 𝐙 b := by
  obtain rfl | ⟨D, Q, near, l, m⟩ := m
  · simp [action_zero]
  refine 𝕋.induction (p := fun D s => ∀ a b : Deg H, IsConvex a.1 → IsConvex b.1 → a.1 + D ≤ b.1 → ∀ v ∈ 𝐙 a, (𝕋.action A big).act a b s *ᵥ v ∈ 𝐙 b)
    (fun near m slow e a b p q l v i => ?_) (fun _ m n u h k a b p q l v i => ?_) near.convex ((Tests.Tower.mem_sec near).2 m) a b p q (le_sub_iff_add_le'.1 l)
  · obtain ⟨k⟩ := slow.nonempty_cleared big near
    refine mem_of_den piece q (by rw [mulVec_mulVec, (acts A big (𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m)).left]) fun θ z =>
      ⟨_, isUnit_toEven k.unit, k.eventually_den big z, ?_⟩
    rw [mulVec_mulVec, ← Cleared.den, k.solves A big slow near m e l θ z]
    refine limitMatrix_mem ((k.eventually_mem big z l).mono fun _ h => ?_) v i
    rintro _ ⟨w, rfl⟩
    refine List.sum_induction (· *ᵥ W a *ᵥ w ∈ Mx.img (W _)) (fun _ _ x y => by rw [add_mulVec]; exact add_mem x y) (by simp) (List.forall_mem_map.2 fun t m => ?_)
    refine (congrArg (· ∈ Mx.img (W _)) ?_).mpr (piece.mem p (isConvex_add q z.le rfl) (toEven_mem (h.2 t m)) ⟨_, odd_mulVec (o a) (ev t.2) w⟩)
    ext; simp only [mulVec, dotProduct, Matrix.smul_apply, op_smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  obtain ⟨w, j, rfl⟩ := map_action A big n u (Mx.fg_img _) (proj_piece piece p) (h a a p p (add_zero _).le) v i
  rw [mulVec_mulVec, action_mul_narrow A big m n l]; exact k a b p q l w j

end FormsAsCovers.Summit.Near.EvenSiteBaseChange
