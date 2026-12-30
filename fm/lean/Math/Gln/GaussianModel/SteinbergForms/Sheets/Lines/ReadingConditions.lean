import Gln.GaussianModel.SteinbergForms.Sheets.Lines.Matching
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.MatrixLimits
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open Finset hiding val card diag mem_inter
open Fintype (card)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K L : Lin} [Tensor K] [ValuedField K] {Λ N : Type} [Fintype Λ] [Fintype N] {ε κ θ : ℝ} {T : Set Site}

def sols (l : Λ → L.Map Unit Unit) (M : Λ → L.Sub Unit) : L.Sub Unit := inter fun a => (l a).preimage (M a)

def relation (l : Λ → L.Map Unit Unit) (M : Λ → L.Sub Unit) : L.Sub (Λ ⊕ Unit) :=
  inter fun a => ((l a).graph ⊔ (M a).map .inr).comap (.pull (Sum.elim .inr fun _ => .inl a))

theorem mem_relation {l : Λ → L.Map Unit Unit} {M v} : v ∈ relation l M ↔ ∀ a, (fun _ => v (.inl a)) - l a (fun u => v (.inr u)) ∈ M a := by
  refine mem_inter.trans (forall_congr' fun a => Lin.Sub.mem_sup.trans ⟨?_, fun h => ⟨_, ?_, _, ⟨_, h, rfl⟩, sub_add_cancel ..⟩⟩)
  · rintro ⟨x, g, _, ⟨y, m, rfl⟩, e⟩
    obtain rfl := eq_sub_of_add_eq e
    simp [Lin.Map.mem_graph] at g
    simpa [g, Pi.sub_def] using m
  · simp [Lin.Map.mem_graph]

def kernel (a : Λ → Bop K) : K.Sub Unit := inter fun x => (val (a x)).ker

variable {a b l q : Λ → Bop K} {M : Λ → K.Sub Unit} {c d r u v : Bop K} {X Z : K.Sub Unit}

@[simp] theorem mem_kernel {x} : x ∈ kernel a ↔ ∀ k, val (a k) x = 0 := by simp [kernel]
theorem kernel_mul (a : Λ → Bop K) (u) : kernel (a · * u) = (val u).preimage (kernel a) := by ext; simp

theorem excess_kernel_le₂ (h : ∀ k, rk ((val (a k)).image X) ≤ ε) : exc X (kernel a) ≤ card Λ * ε := by
  have this (s : Finset Λ) : exc X (s.inf fun k => (val (a k)).ker) ≤ #s * ε := by
    induction s using Finset.cons_induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | cons k s _ i => grw [inf_cons, excess_inf_le₂, i, ← Lin.Map.rk_image, h, card_cons]; push_cast; linarith
  exact (excess_mono₃ le_rfl fun _ => by simp).trans (this univ)

theorem excess_image_le_rank_sub (c d : Bop K) (X) : exc ((val c).image X) ((val d).image X) ≤ (c - d).rank :=
  (Lin.Map.excess_image_le_rk_sub ..).trans (rk_mono (Lin.Map.image_mono _ le_top))

theorem excess_kernel (h : ∀ k, ∃ w, (b k - w * a k).rank ≤ ε) : exc (kernel a) (kernel b) ≤ card Λ * ε := excess_kernel_le₂ fun k => by
  obtain ⟨w, h⟩ := h k
  rw [← excess_bot₂]
  exact (excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 fun x m => by simp [mem_kernel.1 m])).trans ((excess_image_le_rank_sub ..).trans h)

variable [SteinbergRankThree.Datum]

theorem exists_matrix {f : K.Map N Λ} (h : f.act (ball 0) ≤ ball 0) : ∃ A : Matrix Λ N (Bop K), (∀ u v, ‖A u v‖ ≤ 1) ∧ toMap A = f := by
  classical
  choose s e using exists_incl (α := N)
  have k (u : Λ) (v) : Divisible 0 ((Lin.Map.ofMat (.pull fun _ => u)).comp (f.comp (.ofMat (s v)))) := by
    simp only [Divisible, act_comp, act_ofMat]; exact map_le_ball _ ((act_mono f (map_le_ball _ le_rfl)).trans h)
  refine ⟨.of fun u v => .mk _ ⟨0, k u v⟩, fun u v => norm_le_one_iff.2 (k u v), ?_⟩
  ext x u
  simp only [toMap_apply, Matrix.of_apply, val_mk, Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app, e]
  rw [← Finset.sum_apply, ← map_sum]; exact congrArg (f · u) (by ext; simp)

theorem image_le_of_aux (h : c ∈ aux K T) (o : On T Z) : (val c).image Z ≤ Z := by
  have := span.mono (h.2.act_le (M := sub Z) (by sites) h.1)
  rwa [span_act, span_sub] at this

def loss (θ : ℝ) (l : Λ → Bop K) (M : Λ → K.Sub Unit) : ℝ := rk ((relation (val <| l ·) M).map .fst) - test θ .fst (relation (val <| l ·) M)

structure Along (q : Bop K) (M : K.Sub Unit) : Prop where
  norm_le : ‖q‖ ≤ 1
  idem : q * q = q
  mem {x} : x ∈ M ↔ val q x = 0

theorem exists_approx_bounded_inverse (hq : ∀ k, Along (q k) (M k)) (p : 0 < θ) (h : loss θ l M ≤ ε) (o : d.On ∅) (n : ‖d‖ ≤ (ℓ : ℝ) ^ (-θ)) :
    ∃ G : Λ → Bop K, (∀ k, ‖G k‖ ≤ 1) ∧ ∀ (y : Λ → Bop K) (V : K.Sub Unit), (∀ v ∈ V, ∃ x, ∀ k, val (q k * l k) x = val (y k) v) →
      rk V - ε ≤ rk (kernel fun k => q k * l k * ∑ j, G j * y j - y k * d) := by
  classical
  unfold loss at h
  set R := relation (val <| l ·) M
  let col (y : Λ → Bop K) : K.Map Unit Λ := toMap (.of fun k _ => y k)
  have hc (y x) : col y x = fun k => val (y k) x () := by ext; simp [col, toMap_apply]
  let Q := toMap (Matrix.diagonal q)
  have hQ (x) : Q x = fun k => val (q k) (fun _ => x k) () := by ext k; rw [toMap_apply, Fintype.sum_eq_single k fun _ h => by simp [h.symm]]; simp
  clear_value col Q
  set A := col fun k => q k * l k
  have idem (k x) : val (q k) (val (q k) x) = val (q k) x := congr(val $((hq k).idem) x)
  obtain ⟨X, st⟩ := exists_isStage θ ((lat R).map .fst)
  have le : A.range ≤ R.map .fst := Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2
    ⟨Sum.elim (A x) x, mem_relation.2 fun k => (hq k).mem.2 (by simpa [A, hc, sub_eq_zero] using idem ..), by simp⟩
  have near : exc A.range X ≤ ε := by
    grw [le, excess_of_ge₂ (by simpa using st.le_span), ← red.rk_eq X, st.red_eq, ← h, ← rkMod_le_rk_lead _ p, test_eq_rkMod]
  obtain ⟨e, -, fix, act⟩ := exists_proj_act (ball 0) (A.range ⊓ X)
  have : ((diag Λ (val d)).comp e).act (ball 0) ≤ A.act (ball 0) := calc
    _ ≤ twist θ (lat (A.range ⊓ X)) := by rw [act_comp, act, inf_comm]; exact o.act_diag_le ((exists_lies (lat _)).elim fun _ h => Lies.mono h.2 (by simp)) n
    _ = Q.act (twist θ (lat (A.range ⊓ X))) := (act_one _).symm.trans (act_congr (by
      simpa using inf_le_of_left_le (b := X) (Lin.Map.image_le_iff.2 fun x _ => by simp [A, hc, hQ, idem] : A.range ≤ (1 - Q).ker)))
    _ ≤ (Q.comp (.ofMat .fst)).act (lat R) := by rw [act_comp, act_ofMat]; exact act_mono _ (le_trans (by gcongr; exact inf_le_right) st.low)
    _ = (A.comp (.ofMat .snd)).act (lat R) := act_congr fun x m => by
      have this (k) := (hq k).mem.1 (mem_relation.1 (show x ∈ R by simpa using m) k)
      simp only [map_sub, sub_eq_zero] at this
      simp [A, hc, hQ, this]
    _ ≤ _ := by rw [act_comp, act_ofMat]; exact act_mono _ (map_le_ball _ inf_le_right)
  obtain ⟨_, int, eq⟩ := exists_comp_of_act_le this
  obtain ⟨G, norm, rfl⟩ := exists_matrix int
  refine ⟨G (), norm (), fun y V k => ?_⟩
  have sub : (col y).image V ≤ A.range := Lin.Map.image_le_iff.2 fun v m => (k v m).elim fun x k =>
    Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨x, trivial, by simp only [A, hc, k]⟩)
  have : exc V ((col y).preimage X) ≤ ε := by grw [Lin.Map.image_le_iff.1 sub, Lin.Map.excess_preimage_le₄, near]
  refine (sub_le_comm.1 ((excess_eq_rank_sub_rank_inf₂ ..).ge.trans this)).trans (rk_mono fun v m => mem_kernel.2 fun j => ?_)
  have := congr($eq (col y v) j)
  rw [Lin.Map.comp_apply, Lin.Map.comp_apply, fix _ ⟨sub (Lin.Map.mem_image.2 ⟨v, m.1, rfl⟩), Lin.Map.mem_preimage.1 m.2⟩,
    show toMap G (col y v) = val (∑ j, G () j * y j) v by ext; simp [toMap_apply, hc]] at this
  rw [map_sub, Lin.Map.sub_apply, sub_eq_zero, ← o.central]
  simp only [A, hc, diag_apply] at this
  exact funext fun _ => this

structure Counts (ε κ : ℝ) (d : Bop K) (l : Λ → Bop K) : Prop where
  le_kernel : κ - ε ≤ rk (kernel l)
  inverse : ∃ G : Λ → Bop K, (∀ k, ‖G k‖ ≤ 1) ∧ (d - ∑ k, G k * l k).rank ≤ κ + ε

structure LineReads (ε κ : ℝ) (Z : K.Sub Unit) (d : Bop K) (l : Λ → Bop K) (r : Bop K) : Prop extends Counts ε κ d l where
  exc_le : exc ((val r).image (kernel l)) Z ≤ ε
  sections (p : Bop K) : ‖p‖ ≤ 1 → (val p).range ≤ Z → ∃ x : Bop K, ‖x‖ ≤ 1 ∧ (∀ k, (l k * x).rank ≤ ε) ∧ (r * x - r * p * d).rank ≤ ε

structure Reads (ε κ : ℝ) (Z : K.Sub Unit) (d : Bop K) (a : Λ → Bop K) (ρ : N → Bop K) : Prop extends Counts ε κ d a where
  exc_le (m) : exc ((val (ρ m)).image (kernel a)) Z ≤ ε
  sections (p : Bop K) : ‖p‖ ≤ 1 → (val p).range ≤ Z →
    ∃ x : N → Bop K, (∀ m, ‖x m‖ ≤ 1) ∧ (∀ m k, (a k * x m).rank ≤ ε) ∧ (∑ m, ρ m * x m - p * d).rank ≤ card N * ε

theorem lineReads (hq : ∀ k, Along (q k) (M k)) (p : 0 < θ) (h : loss θ l M ≤ ε) (h' : loss θ (Option.elim · r l) (Option.elim · ⊥ M) ≤ ε) (o : d.On ∅)
    (n : ‖d‖ ≤ (ℓ : ℝ) ^ (-θ)) (m : r ∈ aux K T) (oZ : On T Z) (near : dist ((val r).image (sols (val <| l ·) M)) ((val r).image Z) ≤ ε) :
    LineReads (2 * ε) (rk (sols (val <| l ·) M)) Z d (fun k => q k * l k) r := by
  have ε0 := dist_nonneg.trans near
  rw [show sols (val <| l ·) M = kernel fun k => q k * l k by ext; simp [sols, (hq _).mem]] at near ⊢
  refine ⟨⟨by linarith, ?_⟩, by grw [← image_le_of_aux m oZ, excess_le_dist₂, near]; linarith, fun y ny le => ?_⟩
  · obtain ⟨G, norm, k⟩ := exists_approx_bounded_inverse hq p h o n
    have := k (fun k => q k * l k) ⊤ fun v _ => ⟨v, fun _ => rfl⟩
    simp only [← mul_sub] at this
    rw [kernel_mul, Lin.Map.rk_preimage, rk_top] at this
    exact ⟨G, norm, (rank_sub_comm ..).trans_le ((rk_le_rk_add_excess _ (kernel fun k => q k * l k)).trans (by linarith))⟩
  obtain ⟨G, norm, k⟩ := exists_approx_bounded_inverse (q := (Option.elim · 1 q)) (M := (Option.elim · ⊥ M)) (Option.forall.2 ⟨⟨by simp, by simp, by simp⟩, hq⟩) p h' o n
  replace k := k (Option.elim · (r * y) 0) ((val (r * y)).preimage ((val r).image (kernel fun k => q k * l k))) fun v m => by
    simpa [Option.forall, and_comm] using m
  rw [Lin.Map.rk_preimage, range_mul] at k
  have : exc ((val r).image (val y).range) ((val r).image (kernel fun k => q k * l k)) ≤ ε := by grw [le, excess_le_dist₂, dist_comm, near]
  have each {a : Option Λ → Bop K} (h : Nat.card Unit - 2 * ε ≤ rk (kernel a)) (k) : (a k).rank ≤ 2 * ε := by
    unfold rank; linarith [(val (a k)).rk_ker_add_range, rk_mono (show kernel a ≤ (val (a k)).ker from fun _ m => mem_inter.1 m k)]
  replace k := each (le_trans (by linarith) k)
  exact ⟨G none * (r * y), Zeros.mul_le (norm _) (Zeros.mul_le m.1 ny), fun j => by simpa using k (some j), by simpa using k none⟩

theorem LineReads.transfer {ρ J : Bop K} {c J' : Λ → Bop K} {g g' : N → Bop K} (h : LineReads ε κ Z d (fun k => q k * l k) r) (o : d.On ∅) (oZ : On T Z)
    (oq : ∀ k, (q k).On T) (mu : u ∈ aux K T) (mv : v ∈ aux K T) (uv : u * v = 1) (mc : ∀ k, c k ∈ aux K T) (hc : ∀ k, Matches T ε u (c k) (l k) (J' k))
    (mρ : ρ ∈ aux K T) (hρ : Matches T ε u ρ r J) (mg : ∀ m, g m ∈ aux K T ∧ g' m ∈ aux K T) (fill : ∑ m, g m * J * g' m = 1) :
    Reads ((card Λ + 4) * ε) κ Z d (fun k => q k * c k) (g · * ρ) := by
  have ε0 := (rank_nonneg _).trans hρ.kills
  have ε1 : 0 ≤ card Λ * ε := by positivity
  have comm {w} (m : w ∈ aux K T) (k x) : w * (q k * x) = q k * (w * x) := (m.2.commute (oq k) disjoint_compl_left).left_comm x
  have vu (x) : u * (v * x) = x := by rw [← mul_assoc, uv, one_mul]
  have onto : (val u).range = ⊤ := (Lin.Map.surjective_iff _).1 fun x => ⟨val v x, congr(val $uv x)⟩
  have forth (k) : (q k * c k * u - c k * u * (q k * l k)).rank ≤ ε := rank_of_eq (rank_left (hc k).kills (q k)) (by noncomm_ring [comm mu, comm (mc k)])
  choose w mw hw using fun k => (hc k).left
  have back (k) : (w k * (q k * c k * u) - q k * l k).rank ≤ ε := rank_of_eq (rank_left (hw k) (q k)) (by noncomm_ring [comm (mw k)])
  refine ⟨⟨?_, ?_⟩, fun m => ?_, fun p np le => ?_⟩
  · have := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl (excess_kernel fun k => ⟨_, forth k⟩))
    rw [kernel_mul, Lin.Map.rk_preimage, onto, excess_of_ge₂ le_top, rk_top] at this
    linarith [h.le_kernel]
  · obtain ⟨G, norm, k⟩ := h.inverse
    refine ⟨fun k => u * (G k * w k), fun k => Zeros.mul_le mu.1 (Zeros.mul_le (norm k) (mw k).1),
      (rank_of_eq (rank_right (rank_left (rank_sub k (rank_sum fun k => rank_left (back k) (G k))) u) v) ?_).trans (by linarith)⟩
    simp [mul_sub, sub_mul, mul_sum, sum_mul, mul_assoc, uv, (o.central v).eq, vu]
  · have a := (excess_image_le_rank_sub (g m * ρ * u) (g m * ρ * u * r) (kernel fun k => q k * l k)).trans (rank_of_eq (rank_left hρ.kills (g m)) (by noncomm_ring))
    have b := (excess_mono₃ le_rfl (image_le_of_aux (mul_mem (mul_mem (mg m).1 mρ) mu) oZ)).trans ((Lin.Map.excess_image_le₄ ..).trans h.exc_le)
    have c := ((val (g m * ρ * u)).excess_image_le₄ ..).trans (excess_kernel fun k => ⟨_, (rank_sub_comm ..).trans_le (back k)⟩)
    rw [← Lin.Map.image_comp] at b
    have := (excess_triangle₄ ..).trans (add_le_add c ((excess_triangle₄ ..).trans (add_le_add a b)))
    rw [map_mul, Lin.Map.mul_eq_comp, Lin.Map.image_comp, kernel_mul, Lin.Map.image_preimage, onto, top_inf_eq] at this
    linarith
  obtain ⟨t, mt, ht⟩ := hρ.right
  have mem (m) := mul_mem (mul_mem mv mt) (mg m).2
  choose x norm kill read using fun m => h.sections (v * t * g' m * p) (Zeros.mul_le (mem m).1 np) (by grw [range_mul, le, image_le_of_aux (mem m) oZ])
  refine ⟨(u * x ·), fun m => Zeros.mul_le mu.1 (norm m), fun m k =>
    (rank_of_eq (rank_add (rank_right (forth k) (x m)) (rank_left (kill m k) (c k * u))) (by noncomm_ring)).trans (by linarith), ?_⟩
  rw [← one_mul (p * d), ← fill, sum_mul, ← sum_sub_distrib]
  exact rank_sum fun m => (rank_of_eq (rank_left (rank_sub (rank_add (rank_right hρ.kills (x m - v * t * g' m * p * d)) (rank_left (read m) (ρ * u)))
    (rank_right ht (g' m * p * d))) (g m)) (by noncomm_ring [vu])).trans (by linarith)

end SteinbergForms.Sheets.Lines
