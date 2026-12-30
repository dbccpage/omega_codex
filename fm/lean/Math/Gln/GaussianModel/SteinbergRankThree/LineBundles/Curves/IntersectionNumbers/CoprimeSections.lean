import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.LocalUnits

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Filter Topology Multiset
universe u
variable {M : Weights} {R : Type u} [Ring R] {c : AddSubmonoid M.Λ} {P : NefGradedModule M R} (X : P.Sub) {xs ys : Multiset (Sect M)} {b : M.nef}

theorem tendsto_generic {A B : Type} [AddCommGroup A] [AddCommGroup B] {φ : A →+ B} (h : Function.Surjective φ) : Tendsto φ (generic A) (generic B) :=
  tendsto_iInf.2 fun s => tendsto_principal.2 <|
    mem_iInf_of_mem ⟨φ ⁻¹' s, s.2.1.preimage h, fun x m y => by simpa using s.2.2 _ m (φ y)⟩ (mem_principal_self _)

theorem mult_le {x} (m : x ∈ xs) : mult P x b ≤ ideal X xs b := le_sup_of_le_right (le_iSup₂ (f := fun x _ => mult P x b) x m)

theorem mult_le_of_eq (x y : Sect M) {z : Sect M} {p q} (i : x ∈ xs) (j : y ∈ xs) (a) (e : a + total Sect.deg xs = b) (r : ℚ)
    (h : r • z.val = x.val * p + y.val * q) (n : r ≠ 0) (u : p ∈ M.sec (z.deg - x.deg)) (v : q ∈ M.sec (z.deg - y.deg)) : mult P z b ≤ ideal X xs b := by
  refine iSup₂_le fun d k => ?_
  have w {x : Sect M} {p} (i : x ∈ xs) (u : p ∈ M.sec (z.deg - x.deg)) : x.val * p ∈ into P (⊤ : Submodule R (P.obj d)) (ideal X xs b) := by
    obtain ⟨ys, rfl⟩ := exists_cons_of_mem i
    have f : a + total Sect.deg ys + x.deg = b := by rw [← e, total_cons]; abel
    refine mul_mem_into_top (x.mem_sub f) ?_ ((mult_eq f).ge.trans (mult_le X i))
    have := congrArg Subtype.val (f.trans k.symm)
    convert u using 2; push_cast at this ⊢; grind
  rintro _ ⟨s, rfl⟩
  have := add_mem (w i u) (w j v)
  rw [← h, Submodule.smul_mem_iff _ n] at this; exact this.1.2 s trivial

variable [Length R] {s t : M.S} {A B L : Cone c} {F : Sys c}

structure Pencil (s t : M.S) (A B L : Cone c) (F : Sys c) : Prop where
  left : s ∈ M.sec (A - L)
  right : t ∈ M.sec (B - L)
  deg : (F.deg : M.Λ) = A + B - L
  mem {f} : f ∈ F.space ↔ ∃ x ∈ M.sec A, ∃ y ∈ M.sec B, t * x + s * y = f

section
variable [∀ a, Short R (P.obj a)]

theorem colength_le (h : ∀ y ∈ ys, mult P y b ≤ ideal X xs b) : colength X xs b ≤ colength X ys b :=
  sub_le_sub_left (realLength_mono (sup_le le_sup_left (iSup₂_le h))) _

theorem semi_list {G : Type} [AddCommGroup G] (I : List (Σ K : Sys c, G →+ K.space)) (a) :
    Semi fun g => cut X (I.map fun i => i.1.free.sect (i.2 g) : List _) a :=
  (semi_cut X Sigma.fst (I : Multiset (Σ K : Sys c, G →+ K.space)) a).comp (.pi Sigma.snd)

theorem tendsto_three (A B D : Sys c) (a) : Tendsto (fun g : A.space × B.space × D.space =>
    cut X {A.free.sect g.1, B.free.sect g.2.1, D.free.sect g.2.2} a) (generic _) (𝓝 (least X {A, B, D} a)) := by
  have s := semi_list X (G := A.space × B.space × D.space)
    [⟨A, .fst ..⟩, ⟨B, .mk' (·.2.1) fun _ _ => rfl⟩, ⟨D, .mk' (·.2.2) fun _ _ => rfl⟩] a
  refine s.tendsto.trans_eq (congrArg _ (le_antisymm (le_ciInf fun ⟨xs, z⟩ => ?_)
    (le_ciInf fun _ => least_le X (.cons ⟨_, rfl⟩ (.cons ⟨_, rfl⟩ (.cons ⟨_, rfl⟩ .zero))) a)))
  obtain ⟨_, _, ⟨x, rfl⟩, p, rfl⟩ := rel_cons_right.1 z
  obtain ⟨_, _, ⟨y, rfl⟩, q, rfl⟩ := rel_cons_right.1 p
  obtain ⟨_, _, ⟨d, rfl⟩, r, rfl⟩ := rel_cons_right.1 q
  obtain rfl := rel_zero_right.1 r
  exact ciInf_le s.bdd (x, y, d)

theorem colength_le_cons (p : P.Regular) {K : M.nef} {n} {r : Fin n → M.S} (N : M.IsNet K r) {w : Sect M} (a) (e : n • K + a + K + w.deg = b)
    (h : ∀ i, mult P (w * ⟨r i, K, M.net_mem N i⟩) b ≤ ideal X xs b) : colength X xs b ≤ colength X (w ::ₘ xs) b := by
  have o := lenMod_eq_zero.1 (p.surjective (a := n • K + a) (b := n • K + a + K) N (by simp) (by convert (a + K).2 using 1; push_cast; abel))
  have := length_map_sup_sub_le (P.act _ b w.val) (B := ⨆ i, LinearMap.range (P.act (n • K + a) (n • K + a + K) (r i))) (B' := ideal X xs b)
    ((Submodule.map_iSup ..).trans_le (iSup_le fun i => mult_eq (P := P) (x := ⟨r i, K, M.net_mem N i⟩) rfl ▸ (map_mult e).trans (h i))) ⊤
  rw [Submodule.map_top, ← mult_eq e, ← ideal_cons] at this; unfold colength; linarith

@[simps] def Sect.move (x : Sect M) (u : M.sec x.deg) (τ : ℤ) : Sect M := ⟨x.val + τ • u, x.deg, add_mem x.mem (zsmul_mem u.2 τ)⟩

theorem exists_move (x y f d : Sect M) (u v) (a) {ε : ℝ} (p : 0 < ε) (z : t * x.val + s * y.val = 0) (j : t * Subtype.val u + s * Subtype.val v = f.val)
    (m : t ∈ M.sec (f.deg - x.deg)) (n : s ∈ M.sec (f.deg - y.deg)) : ∃ τ, cut X {x.move u τ, y.move v τ, d} (a + f.deg) ≤ cut X {f, x, y, d} a + ε := by
  obtain ⟨τ, l, o⟩ := (((semi_cut (c := ⊤) X (fun i : Σ x : Sect M, M.sec x.deg => .full ⟨i.1.deg, trivial⟩) {⟨f, 0⟩, ⟨x, u⟩, ⟨y, v⟩, ⟨d, 0⟩} a).line
    (fun i => ⟨i.1.val, i.1.mem⟩) Sigma.snd ε p).and (eventually_cofinite_ne 0)).exists
  change cut X {f.move 0 τ, x.move u τ, y.move v τ, d.move 0 τ} a ≤ cut X {f, x, y, d} a + ε at l
  have e (x : Sect M) : x.move 0 τ = x := by ext <;> simp
  rw [e, e] at l
  refine ⟨τ, le_trans ?_ l⟩
  rw [cut_eq X (a := a) _ (by rw [insert_eq_cons, total_cons, ← add_assoc])]
  refine colength_le X (forall_mem_cons.2 ⟨?_, fun _ => mult_le X⟩)
  refine mult_le_of_eq X (x.move u τ) (y.move v τ) (mem_cons_self ..) (mem_cons_of_mem (mem_cons_self ..)) _ rfl τ ?_ (Int.cast_ne_zero.2 o) m n
  simp only [Int.cast_smul_eq_zsmul, Sect.move_val, zsmul_eq_mul]; linear_combination -z - τ * j

theorem Pencil.degenerate (h : Pencil s t A B L F) (p : P.Regular) (D : Cone c) {a K : M.nef} {n} {r : Fin n → M.S} (N : M.IsNet K r)
    (g : ∀ i, ∃ p ∈ M.sec (K - (A - L)), ∃ q ∈ M.sec (K - (B - L)), s * p + t * q = r i) (o : ∃ e, n • K + K + e = a) :
    least X {.full A, .full B, Sys.full D} (a + F.deg) ≤ least X {F, .full L, .full D} (a + F.deg) := by
  refine ge_of_tendsto' (tendsto_three X ..) fun ⟨f, w, d⟩ => le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨x, u, y, v, j⟩ := h.mem.1 f.2
  have deg := h.deg
  let sw : Sect M := ⟨s * w, A, of_eq (M.mul_mem h.left w.2) (sub_add_cancel ..)⟩
  let tw : Sect M := ⟨-(t * w), B, neg_mem (of_eq (M.mul_mem h.right w.2) (sub_add_cancel ..))⟩
  obtain ⟨τ, l⟩ := exists_move X sw tw (F.free.sect f) ((Sys.full D).free.sect d) ⟨x, u⟩ ⟨y, v⟩ a pos (by dsimp only [sw, tw]; ring) j
    (of_eq h.right (show _ = (F.deg - A : M.Λ) by rw [deg]; abel)) (of_eq h.left (show _ = (F.deg - B : M.Λ) by rw [deg]; abel))
  refine le_trans (least_le X ?_ _) (l.trans (add_le_add ?_ le_rfl))
  · exact .cons ⟨⟨_, (sw.move ⟨x, u⟩ τ).mem⟩, rfl⟩ (.cons ⟨⟨_, (tw.move ⟨y, v⟩ τ).mem⟩, rfl⟩ (.cons ⟨d, rfl⟩ .zero))
  obtain ⟨k, o⟩ := o
  refine (colength_le_cons X p N (w := (Sys.full L).free.sect w) (k + F.deg.1 + F.deg.1 + D.1) ?_ fun m => ?_).trans
    ((colength_le X fun _ m => mult_le X ?_).trans_eq (cut_eq _ _ ?_).symm)
  on_goal 2 =>
    obtain ⟨p, u, q, v, g⟩ := g m
    exact mult_le_of_eq X sw tw (p := p) (q := -q) (mem_cons_of_mem (mem_cons_self ..)) (mem_cons_of_mem (mem_cons_of_mem (mem_cons_self ..))) _ rfl 1
      (by change _ • (w * r m) = s * w * p + -(t * w) * -q; rw [← g, one_smul]; ring) one_ne_zero
      (of_eq u (show _ = (L + K - A : M.Λ) by abel)) (of_eq (neg_mem v) (show _ = (L + K - B : M.Λ) by abel))
  on_goal 2 => simp only [insert_eq_cons, mem_cons] at m ⊢; rcases m with m | m | m <;> simp only [m, true_or, or_true]
  all_goals ext; simp only [sw, tw, ← o, insert_eq_cons, total_cons, total_singleton, Free.sect_deg, Sys.full_deg, AddSubmonoid.coe_add, deg]; abel

theorem Pencil.link (h : Pencil s t A B L F) (D : Cone c) (a : M.nef) :
    least X {F, .full (A + B), .full D} a ≤ least X {.full A, .full B, Sys.full D} a + least X {F, F, .full D} (a + L) := by
  let φ : M.sec A × M.sec B × F.space × M.sec D →+ F.space × F.space × M.sec D :=
    .mk' (fun g => (⟨t * g.1 + s * g.2.1, h.mem.2 ⟨_, g.1.2, _, g.2.1.2, rfl⟩⟩, g.2.2)) fun _ _ => by simp; ring
  let ψ : M.sec A × M.sec B × F.space × M.sec D →+ M.sec A × M.sec B × M.sec D := .mk' (fun g => (g.1, g.2.1, g.2.2.2)) fun _ _ => rfl
  refine ge_of_tendsto' (((tendsto_three X (.full A) (.full B) (.full D) a).comp (tendsto_generic (φ := ψ) fun g => ⟨(g.1, g.2.1, 0, g.2.2), rfl⟩)).add
    ((tendsto_three X F F (.full D) _).comp (tendsto_generic (φ := φ) fun g => ?_))) fun ⟨x, y, f, d⟩ => ?_
  · obtain ⟨x, u, y, v, e⟩ := h.mem.1 g.1.2
    exact ⟨(⟨x, u⟩, ⟨y, v⟩, g.2), Prod.ext (Subtype.ext e) rfl⟩
  obtain ⟨x', u, y', v, j⟩ := h.mem.1 f.2
  let S {A : Cone c} (x : M.sec A) := (free_sec A.1).sect x
  let g := S (A := A + B) ⟨x * y' - x' * y, sub_mem (M.mul_mem x.2 v) (M.mul_mem u y.2)⟩
  let k := F.free.sect (φ (x, y, f, d)).1
  let b := a + total Sect.deg {k, g, S d}
  have deg := h.deg
  have e : a + total Sect.deg {S x, S y, S d} + (F.free.sect f).deg = b := by simp [b, k, g, S, Free.sect]; abel
  refine (least_le X (xs := {k, g, S d}) (.cons ⟨_, rfl⟩ (.cons ⟨_, rfl⟩ (.cons ⟨_, rfl⟩ .zero))) _).trans
    ((colength_le_add X (ys := {S x, S y, S d}) e ?_).trans (add_le_add le_rfl ?_))
  · have w {z p q} := mult_le_of_eq X (xs := {k, g, S d}) (z := z) (p := p) (q := q) k g (by simp) (by simp) a rfl 1
    refine (Submodule.map_sup ..).trans_le (sup_le (Submodule.map_le_iff_le_comap.2 fun _ m =>
      Submodule.mem_sup_left (X.act_mem (Sect.mem_sub _ e) m)) ?_)
    simp only [Submodule.map_iSup]; refine iSup₂_le fun z m => (map_mult e).trans ?_
    obtain rfl | rfl | rfl : z = S x ∨ z = S y ∨ z = S d := by simpa using m
    · exact w (p := x') (q := s) (by simp [k, g, S, φ, ← j, Free.sect]; ring) one_ne_zero (by simpa [k, S])
        (by convert h.left using 2; simp [g, S, deg, Free.sect]; abel)
    · exact w (p := y') (q := -t) (by simp [k, g, S, φ, ← j, Free.sect]; ring) one_ne_zero (by simpa [k, S])
        (by convert neg_mem h.right using 2; simp [g, S, deg, Free.sect]; abel)
    · rw [mul_comm]; exact mult_mul_le.trans (mult_le X (by simp))
  · change _ ≤ cut X {k, F.free.sect f, S d} _
    rw [cut_eq _ b (by ext; simp [b, k, g, S, deg, Free.sect]; abel)]
    exact colength_le X fun _ m => mult_le X (by simp only [insert_eq_cons, mem_cons] at m ⊢; rcases m with m | m | m <;> simp [m])

end

theorem exists_pencil (k : c ∈ M.cones) {μ ν} (m : μ ∈ AddSubgroup.closure (c : Set M.Λ)) (n : ν ∈ AddSubgroup.closure (c : Set M.Λ))
    (u : s ∈ M.sec μ) (v : t ∈ M.sec ν) {K : Cone c} {j} {r : Fin j → M.S} (N : M.IsNet K r)
    (g : ∀ i, ∃ p ∈ M.sec (K - μ), ∃ q ∈ M.sec (K - ν), s * p + t * q = r i) :
    ∃ A B L : Cone c, (A : M.Λ) = L + μ ∧ (B : M.Λ) = L + ν ∧ ∃ F, Pencil s t A B L F := by
  obtain ⟨x, y, m⟩ := exists_sub k m
  obtain ⟨x', y', n⟩ := exists_sub k n
  obtain ⟨A, B, L, a, b, d⟩ : ∃ A B L : Cone c, (A : M.Λ) = L + μ ∧ (B : M.Λ) = L + ν ∧ (L : M.Λ) = K + (x + x') - μ - ν :=
    ⟨K + x + y', K + y + x', K + y + y', by push_cast [m, n]; and_intros <;> abel⟩
  exact ⟨A, B, L, a, b, by
    let V (a b) := (M.sec a).map (.mulLeft ℚ t) ⊔ (M.sec b).map (.mulLeft ℚ s)
    have mem {a b f} : f ∈ V a b ↔ ∃ x ∈ M.sec a, ∃ y ∈ M.sec b, t * x + s * y = f := by simp [V, Submodule.mem_sup]
    have le {a b e} (p : ν + a = e) (q : μ + b = e) : V a b ≤ M.sec e := fun f m => by
      obtain ⟨x, i, y, j, rfl⟩ := mem.1 m; exact add_mem (p ▸ M.mul_mem v i) (q ▸ M.mul_mem u j)
    refine ⟨⟨K + (x + x'), V A B, .mul (V := V (K - ν) (K - μ)) (.net N (fun i => ?_) (le (by simp) (by simp))) (free_sec _) (fun f m z w => ?_)
      (le (by push_cast [a, d]; abel) (by push_cast [b, d]; abel))⟩, by simpa [a], by simpa [b], by push_cast [a, b, d]; abel, mem⟩
    · obtain ⟨p, u, q, v, e⟩ := g i; exact mem.2 ⟨q, v, p, u, by rw [← e, add_comm]⟩
    · obtain ⟨p, u, q, v, rfl⟩ := mem.1 m
      exact mem.2 ⟨p * z, by convert M.mul_mem u w using 2; push_cast [a, d]; abel, q * z, by convert M.mul_mem v w using 2; push_cast [b, d]; abel, by ring⟩⟩

theorem link_identity {Λ : Type} [AddCommGroup Λ] (b : Λ → Λ → ℝ) (e : Λ → Λ → Λ → ℝ) (b₁ : ∀ x y z, b (x + y) z = b x z + b y z) (b₂ : ∀ x y, b x y = b y x)
    (e₁ : ∀ w x y z, e (w + x) y z = e w y z + e x y z) (e₂ : ∀ x y z, e x y z = e y x z) (e₃ : ∀ x y z, e x y z = e x z y) (l μ ν δ) :
    letI χ (x y) := b x y + e (x + y + δ) x y / 2
    χ (l + μ) (l + ν) - χ (l + μ + ν) l = b μ ν + e (l + μ + (l + ν) + δ) μ ν / 2 ∧
      χ (l + μ + ν) (l + μ + (l + ν)) = χ (l + μ + ν) l + χ (l + μ + ν) (l + μ + ν) + e l (l + μ + ν) (l + μ + ν) := by
  have u (x y z) : b z (x + y) = b z x + b z y := by rw [b₂, b₁, b₂ x, b₂ y]
  have v (w x y z) : e y (w + x) z = e y w z + e y x z := by rw [e₂, e₁, e₂ w, e₂ x]
  have w (w x y z) : e y z (w + x) = e y z w + e y z x := by rw [e₃, v, e₃ _ w, e₃ _ x]
  simp only [b₁, e₁, u, v, w, b₂ μ l, b₂ ν l, b₂ ν μ, e₂ μ l, e₂ ν l, e₂ ν μ, e₃ _ μ l, e₃ _ ν l, e₃ _ ν μ]; constructor <;> ring

theorem IsImage.apart {X : P.Sub} (h : IsImage X) (k : c ∈ M.cones) {μ ν} (m : μ ∈ AddSubgroup.closure (c : Set M.Λ))
    (n : ν ∈ AddSubgroup.closure (c : Set M.Λ)) (g : M.Generates c {(s, μ), (t, ν)}) (o) : form c o (P.hilbert - X.hilbert) μ ν = 0 := by
  have := short h.1
  obtain ⟨i, K, l, j, r, N, g⟩ := g
  obtain ⟨K, rfl⟩ := exists_cone k l
  replace g (i) : ∃ p ∈ M.sec (K - μ), ∃ q ∈ M.sec (K - ν), s * p + t * q = r i := by
    specialize g i; rw [iSup_pair] at g; simpa [Submodule.mem_sup] using g
  obtain ⟨A, B, L, a, b, F, p⟩ := exists_pencil k m n (i (s, μ) (.inl rfl)) (i (t, ν) (.inr rfl)) N g
  refine Curves.form_eq_zero (mem_quartic.2 ⟨_, h.approx k⟩) fun D => ?_
  have T := h.tendsto k
  have Q := h.approx k
  generalize P.hilbert - X.hilbert = f at *
  obtain ⟨z, w⟩ : ∃ z : Cone c, ∀ κ : Cone c, ∀ q : M.nef, least X {.full A, .full B, Sys.full D} (q + (z + κ).1) ≤ least X {F, .full L, .full D} (q + (z + κ).1) :=
    ⟨j • K + K + F.deg, fun κ q => by
      convert p.degenerate X h.1.regular D (K := K) N (by simpa [a, b] using g) ⟨κ.1 + q, rfl⟩ using 2 <;> push_cast <;> abel⟩
  have lim (κ : Cone c) : Tendsto (fun q : Multiset (Sys c) => form c (weight q + (z + κ).1.1) f μ ν D + top c f (A + B + D) μ ν D / 2) atTop (𝓝 0) := by
    specialize w κ; generalize z + κ = e at w ⊢
    have U := ((T F (.full (A + B)) (.full D) e).sub (T (.full A) (.full B) (.full D) e)).sub (T F F (.full D) (e + L))
    have V := (T F (.full L) (.full D) e).sub (T (.full A) (.full B) (.full D) e)
    have d : (F.deg : M.Λ) = L + μ + ν := by rw [p.deg, a, b]; abel
    simp only [sub_zero] at U V
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le U V (fun q => ?_) fun q => ?_
    all_goals
      have x := p.link X D ((total Sys.deg q).1 + e.1)
      specialize w (total Sys.deg q)
      obtain ⟨u, v⟩ := link_identity (form c (weight q + e) f · · D) (top c f · · · D) (fun _ _ _ => by rw [AddMonoidHom.map_add]; rfl)
        (fun _ _ => form_swap ..) (fun _ _ _ _ => by rw [AddMonoidHom.map_add]; rfl) (fun _ _ _ => top_swap ..) (fun _ _ _ => top_swap₂ ..) L μ ν D
      simp only [Sys.full_deg, AddSubmonoid.coe_add, d, a, b]
      beta_reduce at u v
    · rw [← add_assoc (weight q), form_add c _ L, ← add_assoc (total Sys.deg q).1]; simp only [AddMonoidHom.add_apply]; linarith only [u, v, x]
    · linarith only [u, w]
  have y (κ : Cone c) : top c f κ μ ν D = 0 := by simpa [← add_assoc, form_add] using (lim κ).sub (lim 0)
  replace y (o) : top c f o μ ν D = 0 := by rw [Q.eq.1]; simp [extend_apply, ← Q.top_weight, weight_eq, y]
  replace lim := lim 0
  have e (o') : form c o' f μ ν D = form c o f μ ν D := by rw [← add_sub_cancel o o', form_add]; simp [y]
  simpa [e, y] using lim

end SteinbergRankThree.Bundles.Curves.Forms
