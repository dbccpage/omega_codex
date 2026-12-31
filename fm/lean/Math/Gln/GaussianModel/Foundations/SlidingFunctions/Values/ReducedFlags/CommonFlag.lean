import Gln.GaussianModel.Foundations.SlidingFunctions.Values.ReducedFlags.Packing
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.ReducedFlags.Flags

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Value
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window log_prime_pos)
open Marks (Term)
open RampLaws (hat)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (A : Stage D Z) {h P s s' b ξ : ℝ} {z : Z} {n : ℕ}
  {τ r : ℕ → ℝ} {β : Type*} [Lattice β] [BoundedOrder β] [RankLattice β] {Φ : Flag.Map (L.Sub Unit) β}

theorem share_near {L : Lin} [Ranked L] {K N : L.Sub Unit} {e : ℝ} (l : K ≤ N) (p : rk N < 1) (q : 0 ≤ e) (h : 1 - rk K ≤ (1 + e) * (1 - rk N)) (X) :
    |share N X - share K X| ≤ e := by
  have a : exc X N ≤ exc X K := excess_mono₃ le_rfl l
  have b := excess_triangle₄ X N K; have c := rk_mono l
  have f {N : L.Sub Unit} (p : rk N < 1) : exc X N = share N X * (1 - rk N) := (div_mul_cancel₀ _ (sub_pos.2 p).ne').symm
  rw [f p, f (c.trans_lt p)] at a b; rw [excess_of_ge₂ l] at b
  refine abs_le.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_right ?_ (sub_pos.2 p) <;> nlinarith [share_nonneg K X, share_le_one K X]

def Spanned (h : ℝ) (z : Z) (P s : ℝ) (X : L.Sub Unit) (U : ∀ ω, A.Red h z ω) : Prop :=
  ∃ E : Term {p : _ × _ // A.Maps h z P p.1 p.2}, E.size ≤ s ∧ X ≤ E.eval (·.1.1 ⊔ A.K h z) ∧ ∀ ω, E.eval (·.1.2 ω) ≤ U ω

structure Row (Φ : Flag.Map (L.Sub Unit) β) (b : ℝ) (n : ℕ) (τ : ℕ → ℝ) (h : ℝ) (z : Z) (P : ℝ) (F : L.SubspaceFlag) (U : PrimePlace L → L.SubspaceFlag) : Prop where
  left : F.LawSupportedIn (Icc (-b) b)
  right (ω) : (U ω).LawSupportedIn (Icc (-b) b)
  mean (ω) : (U ω).mean = 0
  spanned (k) : Spanned A h z P (2 * n) (F (τ k)) fun ω => A.red h z ω (U ω (τ k))
  lower : ∀ k < n, Nearly (window D 1 P) A.ε fun ω => rk (U ω (τ k)) ≤ rk (Φ (F (τ k))) + (n : ℝ)⁻¹

structure Reads (Φ : Flag.Map (L.Sub Unit) β) (b : ℝ) (n : ℕ) (τ : ℕ → ℝ) (h : ℝ) (z : Z) (P : ℝ) : Prop where
  grid : Grid b n τ
  allows : A.Allows h (Z.pos z) P
  small : A.ε ≤ (1000 * n ^ 3 : ℝ)⁻¹
  top : rk (⊤ : β) = 1
  rk_le (X) : rk (Φ X) ≤ share (A.K h z) X + 3 * A.ε

variable {A}

namespace Spanned
variable {X Y : L.Sub Unit} {U V : ∀ ω, A.Red h z ω}

theorem of_maps (m : A.Maps h z P X U) : Spanned A h z P 1 X U := ⟨.leaf ⟨(X, U), m⟩, le_rfl, le_sup_left, fun _ => le_rfl⟩
theorem mono (m : Spanned A h z P s X U) (a : s ≤ s') (b : Y ≤ X) (c : ∀ ω, U ω ≤ V ω) : Spanned A h z P s' Y V :=
  m.imp fun _ k => ⟨k.1.trans a, b.trans k.2.1, fun ω => (k.2.2 ω).trans (c ω)⟩
theorem sup : Spanned A h z P s X U → Spanned A h z P s' Y V → Spanned A h z P (s + s') (X ⊔ Y) fun ω => U ω ⊔ V ω :=
  fun ⟨E, a, b, c⟩ ⟨F, d, e, f⟩ => ⟨.sup E F, add_le_add a d, sup_le_sup b e, fun ω => sup_le_sup (c ω) (f ω)⟩

theorem rk_le (m : Spanned A h z P s X U) (l : s ≤ 4 * n) (c : Reads A Φ b n τ h z P) :
    Nearly (window D 1 P) (12 * n * A.ε) fun ω => rk (Φ X) ≤ rk (U ω) + (n : ℝ)⁻¹ := by
  obtain ⟨E, a, x, u⟩ := m
  have one := c.grid.one_le; have := A.ε_pos
  have e : 12 * (4 * n) * A.ε + 3 * A.ε ≤ (n : ℝ)⁻¹ := by grw [c.small]; field_simp; nlinarith
  refine (Maps.le_rk c.allows (fun p : {p : _ × _ // A.Maps h z P p.1 p.2} => p.2) E ?_).mono (by grw [a, l]; linarith) fun ω k => ?_
  · grw [a, l, ← (inv_le_inv₀ A.R_pos (by positivity)).1 (A.inv_le.trans c.small)]; linarith [le_self_pow₀ one three_ne_zero]
  · grw [c.rk_le, x, ← shares_eq, k, u, a, l, add_assoc, e]

end Spanned

variable {F G : L.SubspaceFlag} {U V : PrimePlace L → L.SubspaceFlag}

theorem Row.like (w : Row A Φ b n τ h z P F U) (c : Reads A Φ b n τ h z P) :
    Nearly (window D 1 P) 0.02 fun ω => Like b n τ (F.map Φ) (hat ω.2 (D.thick h (Z.pos z - A.t) ω) (U ω)) := by
  have one := c.grid.one_le
  refine (Nearly.all (.range n) fun k m => ((w.spanned k).rk_le (by linarith) c).and (w.lower k (by simpa using m))).mono
    (by grw [c.small, Finset.card_range]; field_simp; nlinarith) fun ω k => ⟨w.left.map _, (w.right ω).map _, by simp [w.mean], fun i m => ?_⟩
  have := k i (by simpa); simp [abs_le] at this ⊢; constructor <;> linarith

theorem Row.closer (u : Row A Φ b n τ h z P F U) (v : Row A Φ b n τ h z P G V) (c : Reads A Φ b n τ h z P) {η : ℝ} (e : η ∈ Icc 0 1)
    (l : 304 * (b ^ 2 / n) ≤ η ^ 2) : Nearly (window D 1 P) 0.1 fun ω => letI r := hat ω.2 (D.thick h (Z.pos z - A.t) ω)
      pair (r (U ω)) (r (V ω)) ≤ pair (centre (F.map Φ)) (centre (G.map Φ)) + η ∧ d2 (centre (F.map Φ)) (centre (G.map Φ)) ≤ d2 (r (U ω)) (r (V ω)) + η := by
  have one := c.grid.one_le
  refine (((u.like c).and (v.like c)).and (Nearly.all (.range n) fun k _ => Nearly.all (.range n) fun i _ =>
    ((u.spanned k).sup (v.spanned i)).rk_le (by linarith) c)).mono (by grw [c.small, Finset.card_range]; field_simp; norm_num) fun ω k => ?_
  have := c.grid.closer c.top (by simp) k.1.1 k.1.2 fun i a j d => (rk_mono (Φ.le_sup ..)).trans (k.2 i (by simpa) j (by simpa))
  refine ⟨by nlinarith [e.1, e.2, this.1], le_of_sq_le_sq ?_ (add_nonneg (d2_nonneg ..) e.1)⟩
  grw [this.2, l, add_sq]; simp [mul_nonneg, e.1]

theorem Reads.row_flag (c : Reads A Φ b n τ h z P) (s : F.LawSupportedIn (Icc (-b) b)) (m : F.mean = 0) (e : ∀ t, rk (Φ (F t)) = rk (F t))
    (k : ∀ t, A.Matches h z P (F t) (A.red h z · (F t))) : Row A Φ b n τ h z P F fun _ => F :=
  ⟨s, fun _ => s, fun _ => m, fun _ => (Spanned.of_maps (k _).toMaps).mono (by linarith [c.grid.one_le]) le_rfl fun _ => le_rfl,
    fun _ _ => .of_forall (by simp [e]) A.ε_pos.le⟩

theorem row_values {X : ℕ → L.Sub Unit} (x : ∀ k, A.Level (τ k) (r k) (X k)) (l : A.b ≤ b) (s : F.LawSupportedIn (Icc (-b) b))
    (f : ∀ t, F t = if t ≤ -b then ⊤ else ((Finset.range n).filter (t ≤ τ ·)).sup X) (a : A.Allows h ξ P) :
    Nearly (onBand Z ξ) (4 * n * A.ε) fun z => ∀ {β : Type*} [Lattice β] [BoundedOrder β] [RankLattice β] {Φ : Flag.Map (L.Sub Unit) β},
      Reads A Φ b n τ h z P → ∀ γ ∈ Aut.on (L := L) A.S, (∀ k < n, r k + A.ε ≤ rk (Φ (γ • X k)) + (n : ℝ)⁻¹) →
        Row A Φ b n τ h z P (γ • F) fun ω => γ • A.Y (z * A.C.frob ω) := by
  have := A.R_pos
  have e : A.R ^ 7 ≤ exp (ξ + P) := by grw [exp_add, ← a.low, ← a.far]; field_simp; exact one_le_pow₀ A.one_le_R
  have sY (z) := (A.cellLawSupportedInIcc z).mono (Icc_subset_Icc (neg_le_neg l) l)
  refine (Nearly.all (.range n) fun k _ => ((x k).maps a (one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans e))).and
    (A.translates (ξ := ξ) a.far' fun _ j => (x k).rk_eq (by grw [j, e]))).mono (by simp; linarith) ?_
  intro z good β _ _ _ Φ c γ o lower
  refine ⟨by simpa, by simp [sY], by simp [A.mean_Y], fun k => ?_, fun k m => (good k (by simpa)).2.imp fun ω j => ?_⟩
  · have one := c.grid.one_le
    rw [Aut.smul_apply, f]; split_ifs with t
    · exact (Spanned.of_maps (c.allows.constant (On _).top Neutral.top z).toMaps).mono (by linarith) le_top fun ω =>
        (redAt _ _).mono (by simp [top_le_iff.1 ((lawSupportedIn_Icc_iff.1 (sY (z * A.C.frob ω))).1.ge.trans (Flag.step_le _ t))])
    have key (S : Finset ℕ) (m : ∀ i ∈ S, i ∈ Finset.range n ∧ τ k ≤ τ i) :
        Spanned A h z P (S.card + 1) (γ • S.sup X) fun ω => A.red h z ω (γ • A.Y (z * A.C.frob ω) (τ k)) := by
      induction S using Finset.cons_induction with
      | empty => exact (Spanned.of_maps (c.allows.constant (On _).bot Neutral.bot z).toMaps).mono (by simp) (by simp) (by simp [Stage.red])
      | cons i S new ih =>
        rw [Finset.forall_mem_cons] at m
        exact ((Spanned.of_maps ((good i m.1.1).1 γ o)).sup (ih m.2)).mono (by simp [add_comm, new]) (by simp) fun ω =>
          sup_le ((redAt _ _).mono (by simpa using Flag.step_le _ m.1.2)) le_rfl
    exact (key _ fun _ => Finset.mem_filter.1).mono (by grw [Finset.card_filter_le]; simp; linarith) le_rfl fun _ => le_rfl
  · have : γ • X k ≤ (γ • F) (τ k) := by rw [Aut.smul_apply, Aut.smul_le_smul, f]; split_ifs; exacts [le_top, Finset.le_sup (by simpa)]
    grw [← this, ← lower k m]; simp; linarith [le_of_abs_le j]

structure IsJets (Φ : Flag.Map (L.Sub Unit) β) (T : Set Site) (v : L.Place) (a : ℝ) (K : L.Sub Unit) : Prop where
  rk_eq (X) : rk (Φ X) = share (redAt v a K) (redAt v a X)
  rk_on {X} : On Tᶜ X → rk (Φ X) = rk X
  sup {X Y} : Neutral X → Neutral Y → Φ (X ⊔ Y) = Φ X ⊔ Φ Y
  joint_on {y z : L.SubspaceFlag} : y.In (On Tᶜ ·) → z.In (On Tᶜ ·) → joint (y.map Φ) (z.map Φ) = joint (hat v a y) (hat v a z)
  rk_smul {γ : Aut L} (X) : γ ∈ Aut.on Tᶜ → rk (Φ (γ • X)) = rk (Φ X)
  joint_smul {γ : Aut L} (y z : L.SubspaceFlag) : γ ∈ Aut.on Tᶜ → joint ((γ • y).map Φ) ((γ • z).map Φ) = joint (y.map Φ) (z.map Φ)

theorem isJets {T v a} {K : L.Sub Unit} (o : On T K) (p : rk K < 1) {f : Flag.Map ((Loc v a).Sub Unit) β} (r : ∀ X, rk (f X) = share (redAt v a K) X)
    (s : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y) : IsJets (f.comp (redMap v a)) T v a K := by
  replace o : On Tᶜᶜ K := by simpa
  have inf (X Y) : rk (f X ⊓ f Y) = rk (f X) + rk (f Y) - rk (f (X ⊔ Y)) := by rw [s]; linarith [rk_sup_add_inf (f X) (f Y)]
  have same {U} (u : On Tᶜ U) : rk (f U) = rk U := by rw [r, share, excess_eq_rank_sub_rank_inf₂, rk_inf_redAt u o, Spec.rk_eq, div_eq_iff (sub_pos.2 p).ne']; ring
  have act {γ : Aut L} (g : γ ∈ Aut.on Tᶜ) (U) : rk (f (γ • U)) = rk (f U) := by
    simp only [r, share, exc]; rw [← Aut.rk_loc_smul γ (U ⊔ _), Aut.loc_smul_sup, Aut.smul_redAt, Aut.smul_eq_self g o]
  refine ⟨fun _ => r _, fun u => (same (on_redAt u)).trans (by simp), fun x y => by simp [redAt_sup x y, s], fun u w => joint_eq _ _ fun i j => ?_,
    fun X g => by simpa using act g (redAt v a X), fun y z g => joint_eq _ _ fun i j => ?_⟩
  · simp only [joint_quadrant, map_apply, Map.comp_apply, redMap_apply, inf]
    rw [same (on_redAt (u i)), same (on_redAt (w j)), same ((On _).sup (on_redAt (u i)) (on_redAt (w j))), ← rk_sup_add_inf, add_sub_cancel_left]
  · simp only [joint_quadrant, map_apply, Map.comp_apply, redMap_apply, inf, Aut.smul_apply, ← Aut.smul_redAt, ← Aut.loc_smul_sup, act g]

theorem IsJets.mean {T v a K} (j : IsJets Φ T v a K) {y : L.SubspaceFlag} (o : y.In (On Tᶜ ·)) : (y.map Φ).mean = y.mean := by
  rw [← mean_fst _ (y.map Φ), j.joint_on o o]; simp

theorem IsJets.exists_pairing [CompleteSpace β] {v a K} (j : IsJets Φ A.C.sites v a K) (W : Flag β) :
    ∃ Λ, IsPairing ‖W‖ Λ ∧ ∀ y : L.SubspaceFlag, y.In (On A.S ·) → Λ y = pair W (y.map Φ) := by
  refine Value.exists_pairing A.countable A.C.countable A.disjoint _ (by simp) fun y z c d e f => ⟨?_, ?_⟩
  · rw [W.pair_comm, W.pair_comm, mul_comm]
    refine (le_of_abs_le (abs_pair_sub_le ..)).trans (mul_le_mul_of_nonneg_right ?_ W.norm_nonneg)
    rw [d2, j.joint_on e f]; exact (isSpec_redMap v a).d2_le y z
  · rw [eq_of_le_of_mean_le (map_add_le fun s t => j.sup (c s) (d t)) (by simp [j.mean e, j.mean f, j.mean (e.add f (isLat_class _) (On.closed ..))])]
    exact le_pair_add_right ..

omit [Sheaves L] [Places L] in
theorem pairing_mono {C C' : ℝ} {Λ : L.SubspaceFlag → ℝ} (h : IsPairing C Λ) (l : C ≤ C') : IsPairing C' Λ :=
  ⟨h.zero, fun a b => (h.lipschitz a b).trans (mul_le_mul_of_nonneg_right l (d2_nonneg ..)), h.le_add⟩

structure IsTest (S : Set Site) (b : ℝ) (y : L.SubspaceFlag) : Prop where
  neutral : y.In (Neutral ·)
  lies : y.In (On S ·)
  mean : y.mean = 0
  isTestLawSupportedInIcc : y.LawSupportedIn (Icc (-b) b)

variable (A) in
structure IsCommon (b h η P₀ P : ℝ) (v : L.Place) (z z' : Z) (Λ : L.SubspaceFlag → ℝ) : Prop where
  pairing : Nearly (window D 1 P) 0.1 fun ω => IsPairing (‖A.Y (z' * A.C.frob ω)‖ + η) Λ
  holds {y} : IsTest A.S b y → Nearly (window D 1 P₀) 0.1 fun ω => letI r := hat ω.2 (D.thick h (Z.pos z - A.t) ω)
    pair (r y) (r (A.Y (z * A.C.frob ω))) ≤ Λ y + η
  fixed {y} {γ : Aut L} : IsTest A.S b y → γ ∈ Aut.on A.S → Nearly (window D 1 P) 0.1 fun ω => letI r := hat ω.2 (D.thick h (Z.pos z' - A.t) ω)
    |Λ (γ • y) - Λ y| ≤ (d2 (r (γ⁻¹ • A.Y (z' * A.C.frob ω))) (r (A.Y (z' * A.C.frob ω))) + η) * ‖y‖
  value {y} : IsTest A.S b y → ∃ a > 0, Nearly (window D 1 P) 0.1 fun ω => letI r := hat ω.2 (D.thick h (Z.pos z' - A.t) ω)
    Λ y - pair (hat v a (A.Y z')) (hat v a y) ≤ (d2 (r (A.Y (z' * A.C.frob ω))) (r (A.Y z')) + η) * ‖y‖

theorem common (levels : A.HasLevels) {ω} (o : A.At ω) {η κ P₀ : ℝ} (hb : A.b ≤ b) (one : (1 : ℝ) ≤ n) (e : η ∈ Icc 0 1) (fine : 304 * (b ^ 2 / n) ≤ η ^ 2)
    (small : A.ε ≤ (1000 * n ^ 3 : ℝ)⁻¹) (εκ : A.ε ≤ κ) (κn : 7 * κ ≤ (n : ℝ)⁻¹) (wide : 6 * A.b ≤ κ * A.w) (thick : A.w ≤ κ ^ 2 * h)
    (a₀ : A.Allows h ξ P₀) (a : A.Allows h ξ P) (k : ℕ) :
    Nearly (onBand Z ξ) (10 * n * κ) fun z => ∃ Λ, IsCommon A b h η P₀ P ω.2 z (z * A.C.frob ω ^ k) Λ := by
  have pε := A.ε_pos; have ph := a.pos; have pb := A.b_pos.trans_le hb; have tiny := A.small
  obtain ⟨τ, r, X, mem, x⟩ := levels.grid (δ := 2 * b / n) (by grw [← hb, ← A.one_le_b, div_eq_mul_inv]; linarith) (-b)
  have g : Grid b n τ := ⟨pb, one, mem⟩
  obtain ⟨V, sV, eV⟩ := exists_flag X τ n pb.le g.le
  have up : 0 ≤ Z.pos (A.C.frob ω ^ k) := by have := log_prime_pos ω.1; simp only [Z.pos_pow, A.C.pos_frob]; positivity
  have pa := Marks.thick_pos o.1 (mul_pos pε ph) (ξ - A.t)
  refine (((row_values x hb sV eV a₀).and (.mul (A.C.frob ω ^ k) (row_values x hb sV eV (a.mono (le_add_of_nonneg_right up))))).and
    (Nearly.all (.range n) fun i _ => (x i).fills o ph a.le pa εκ wide thick ξ)).mono_ae (by grw [εκ]; simp; linarith)
    (ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun z m ⟨⟨low, high⟩, fills⟩ => ?_)
  have pu : 0 < (1 - A.ε) * h := mul_pos (by linarith) ph
  have uh : (1 - A.ε) * h ≤ h := by nlinarith
  have rK := A.rk_K' pu.le (uh.trans a.le) (z * A.C.frob ω ^ k)
  have lt := rK.trans_lt (sub_lt_self 1 (mul_pos pu A.μ'_pos))
  have near {y} (l : redAt ω.2 (D.thick (A.ε * h) (ξ - A.t) ω) (A.K h y) ≤ redAt _ _ (A.K' ((1 - A.ε) * h) (z * A.C.frob ω ^ k))) :=
    share_near (e := 3 * A.ε) l (by simpa) (by positivity) (by
      have := A.μ'_pos; grw [Spec.rk_eq, Spec.rk_eq, rK, A.rk_K ph.le a.le, A.μ_le, sub_sub_cancel, sub_sub_cancel]; field_simp; nlinarith)
  have l₀ := ((o.crosses (h := h) pu.le (mul_pos pε ph) (by linarith) a.le z k).mono (Marks.thick_le o.1 (by positivity) le_rfl (sub_le_sub_right m.1 _))).le o.regular pa
  obtain ⟨β, _, _, _, _, f, rf, sf⟩ := exists_quotient (N := redAt ω.2 (D.thick (A.ε * h) (ξ - A.t) ω) (A.K' ((1 - A.ε) * h) (z * A.C.frob ω ^ k))) (by simpa)
  have J := isJets (T := A.C.sites) (A.C.on_K ..) lt (f := f) (fun X => (rf X).trans (by simp [share, K'])) sf
  generalize f.comp (redMap _ _) = Φ at J
  have off {ι} [Finite ι] {X : L.Sub ι} (o : On A.S X) : On A.C.sitesᶜ X := On.mono o A.disjoint.subset_compl_right
  have reads {y P} (a : A.Allows h (Z.pos y) P) (l) : Reads A Φ b n τ h y P := ⟨g, a, small, by simpa using J.rk_on (On _).top, fun X => by
    grw [J.rk_eq, ← K', sub_le_iff_le_add'.1 (le_of_abs_le (near (y := y) l _)), share, excess_redAt_le, Spec.rk_eq, share]; exact sub_nonneg.2 (rk_le_one _)⟩
  have c₀ := reads (a₀.mono m.1) l₀
  have c := reads (y := z * A.C.frob ω ^ k) (a.mono (by rw [Z.pos_mul]; linarith [m.1])) ((redAt _ _).mono (A.K_le_K' pu.le uh a.le _))
  have lower {γ : Aut L} (o : γ ∈ Aut.on A.S) (i) (l : i < n) : r i + A.ε ≤ rk (Φ (γ • X i)) + (n : ℝ)⁻¹ := by
    rw [J.rk_smul _ (off o), J.rk_eq, ← K']; linarith [fills i (by simpa), (abs_le.1 (near l₀ (redAt _ _ (X i)))).1]
  have v₀ := low c₀ 1 (one_mem _) (lower (one_mem _)); have v := high c 1 (one_mem _) (lower (one_mem _))
  simp only [_root_.one_smul (Aut L)] at v₀ v
  have test {y z P} (t : IsTest A.S b y) (c : Reads A Φ b n τ h z P) :=
    c.row_flag t.isTestLawSupportedInIcc t.mean (fun s => J.rk_on (off (t.lies s))) fun s => c.allows.constant (t.lies s) (t.neutral s) z
  have mean {y} (t : IsTest A.S b y) : (y.map Φ).mean = 0 := (J.mean fun s => off (t.lies s)).trans t.mean
  have norm {y} (t : IsTest A.S b y) : ‖y.map Φ‖ = ‖y‖ := have o (s) := off (t.lies s)
    (sq_eq_sq₀ (by simp) (by simp)).1 (by rw [← pair_self, pair, J.joint_on o o, ← pair]; simp)
  obtain ⟨Λ, pairing, eq⟩ := J.exists_pairing (centre (V.map Φ))
  refine ⟨Λ, ?_, fun t => (v₀.closer (test t c₀) c₀ e fine).imp fun _ k => ?_,
    fun {y γ} t o => ((high c γ⁻¹ (inv_mem o) (lower (inv_mem o))).closer v c e fine).imp fun _ k => ?_, fun {y} t => ⟨_, pa, ?_⟩⟩
  · refine (v.closer (test (y := 0) ⟨(isLat_class _).zero, (isLat_class _).zero, by simp, ?_⟩ c) c e fine).imp fun _ k =>
      pairing_mono pairing (by simpa [centre_eq (y := (0 : Flag β)), hat, (isSpec_redMap _ _).norm] using k.2)
    exact lawSupportedIn_comp _ (.const 0) measurableSet_Icc (by simp [pb.le])
  · rw [Flag.pair_comm, eq _ t.lies, ← centre_eq (mean t)]; exact k.1
  · have t' : IsTest A.S b (γ • y) := ⟨fun s => by simpa using t.neutral s, fun s => Aut.on_smul o (t.lies s), by simp [t.mean], by simp [t.isTestLawSupportedInIcc]⟩
    have : pair (centre (V.map Φ)) ((γ • y).map Φ) = pair (centre ((γ⁻¹ • V).map Φ)) (y.map Φ) := by
      simp only [centre, pair_shift_left, mean t, mean t', mul_zero]; rw [pair, pair, ← J.joint_smul (γ⁻¹ • V) y (off o), smul_inv_smul]
    rw [eq _ t.lies, eq _ t'.lies, this, ← norm t]; exact (abs_pair_sub_le ..).trans (mul_le_mul_of_nonneg_right k.2 (by simp))
  · have oY (s) := off (A.on_Y (z * A.C.frob ω ^ k) s)
    refine (v.closer (c.row_flag ((A.cellLawSupportedInIcc _).mono (Icc_subset_Icc (neg_le_neg hb) hb)) (A.mean_Y _) (fun s => J.rk_on (oY s)) (c.allows.average _)) c e fine).imp
      fun _ k => ?_
    have oy (s) := off (t.lies s)
    refine le_trans ?_ ((le_of_abs_le (abs_pair_sub_le _ _ (y.map Φ))).trans (mul_le_mul k.2 (norm t).le (by simp) (add_nonneg (by simp) e.1)))
    simp only [eq _ t.lies, centre, pair_shift_left, mean t, mul_zero, add_zero]; simp only [pair, J.joint_on oY oy, le_rfl]

end GaussianFoundations.SlidingFunctions.Cells.Value
