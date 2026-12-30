import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedPoleRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Filtration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SheafHypotheses

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over NearSectionPair FormsAsCovers.Powers FormsAsCovers.Summit.Closed
open Grand.Limit (Divisors)
open GaussianFoundations.Galois (SitedFieldEmbedding SubField)
open Free (act act_act act_lim)
open Fintype (card)

variable {F P ρ α : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {o : Deg H} {M : Y.Mod H} {S : Exchange Y.C F}
  {T : NearSectionPair H S} {L : Flat fun _ => M}

theorem onto_lim [Fintype α] {a b : Deg H} {x : α → Y.Ring} (m : ∀ j, x j ∈ Y.all.sec ↑(b - a)) (h : ⨆ j, (mul M a b (x j)).hom.range = ⊤) : ⨆ j, (act L a b (Y.steady (x j))).range = ⊤ :=
  top_unique fun v _ => by
    obtain ⟨v, rfl⟩ := L.lim_surjective v
    choose y e using fun q => (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) _ (v q)).1 (by simpa only [Finset.mem_univ, iSup_true] using h.ge trivial)
    choose t k using fun q j => (y q j).2
    rw [← funext e, ← Finset.sum_fn, map_sum]
    exact Submodule.sum_mem_iSup fun j => ⟨_, (act_lim L (fun _ => m j) (steady_mem (m j)) (t · j)).trans (congrArg _ (funext (k · j)))⟩

variable (L) in
theorem NearSectionPair.onto_pencil (reg : IsRegular M) {a δ : Deg H} (c : Grand.Limit.IsConvex a.1) {z : Fin 2 → _} {w r s : ℝ × ℝ} (div : Products.Lat.Divides Y z (T.deg w) δ) (pos : 0 ≤ w)
    (l : w ≤ r) (e : r + w = s) : (∀ j, Y.steady (z j) ∈ Y.wideSec ↑(a + T.deg s - (a + T.deg r))) ∧ ⨆ j, (act L (a + T.deg r) (a + T.deg s) (Y.steady (z j))).range = ⊤ := by
  have k : T.deg w = a + T.deg s - (a + T.deg r) := by simp [← e]
  rw [k] at div
  exact ⟨(steady_mem <| div.mem ·), onto_lim div.mem <| div.spans reg (by rw [← k, one_smul, add_sub_assoc, ← map_sub]; exact c.add (T.isConvex (sub_nonneg.2 l)))
    (k ▸ T.isConvex pos) (add_sub_cancel ..)⟩

theorem onto_mul {a b c : Deg H} {x y : α → Y.flat.Fn} (p : (∀ j, x j ∈ Y.wideSec ↑(b - a)) ∧ ⨆ j, (act L a b (x j)).range = ⊤)
    (q : (∀ j, y j ∈ Y.wideSec ↑(c - b)) ∧ ⨆ j, (act L b c (y j)).range = ⊤) : ⨆ j : α × α, (act L a c (y j.1 * x j.2)).range = ⊤ := by
  rw [← q.2, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_top (act L b c _), ← p.2, Submodule.map_iSup]
  exact iSup_congr fun j => .trans (congrArg _ (LinearMap.ext fun _ => (act_act L (p.1 j) (q.1 i) _).symm)) (LinearMap.range_comp ..)

theorem NearSectionPair.HasPencils.doubles (h : T.HasPencils) (reg : IsRegular M) {a : ρ → Deg H} (c : ∀ i, Grand.Limit.IsConvex (a i).1) : T.Doubles L a := fun n p => by
  obtain ⟨⟨x, _, _, u, -⟩, y, _, _, v, -⟩ := h (t := n) (mod_cast p)
  rw [Rat.cast_natCast] at u v
  refine ⟨fun j => ![1, y] j.1 * ![1, x] j.2, fun j => by simpa [← Submodule.coe_add, ← map_add] using Y.all.mul (v.mem j.1) (u.mem j.2), fun i => ?_⟩
  simp only [Subring.coe_mul, map_mul]
  exact onto_mul (x := (Y.steady <| ![1, x] ·)) (y := (Y.steady <| ![1, y] ·)) (T.onto_pencil L reg (c i) (r := (n, n)) (s := (↑(2 * n), n)) u (by simp [Prod.le_def]) (by simp) (by simp [two_mul]))
    (T.onto_pencil L reg (c i) (s := (↑(2 * n), ↑(2 * n))) v (by simp [Prod.le_def]) (by simp) (by simp [two_mul]))

variable [Serves Y.C F] {B : Ground} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H} {N : Sites T A} {k : Deg H → ℕ}
  {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (k a)} (G : (Sites.inner R).Folding deg) {W Ω : Lin} [World W] [Arith W] {C : CoverField W} [IsCover C] [Tensor Ω]
  [Complete Ω] [Products Ω] {K : SubField Ω} {σ : SitedFieldEmbedding C.Sq Ω} {h : IsGeneric K σ} (ψ : UltraPower B.E tripleUltrafilter →+* Op (Maass.FieldUltrapower tripleUltrafilter Ω))

set_option maxHeartbeats 600000 in
theorem low_polar {u : Deg H} (cv : Grand.Limit.IsConvex u.1) (pos : 0 ≤ u.1)
    (inj : ∀ i, ∃ W : Matrix (Fin ((Sites.inner R).n (deg i))) (Fin ((Sites.inner R).n (deg i + u))) (Op A.L), W * (Sites.inner R).act (deg i) (deg i + u) 1 = (Sites.inner R).act _ _ 1)
    {t δ : ℝ} {n r : ℚ} (t0 : 0 < t) (δ0 : 0 ≤ δ) (r0 : (0 : ℝ) < r) (one : ∀ i, k (deg i) ≤ 1) (two : ∀ i, k (deg i + u) ≤ 1) (const : ∀ c, K.upow tripleUltrafilter (ψ (N.Φ (emb (Up Y.C) _ c))).graph)
    (fold : ∀ c, K.upow tripleUltrafilter (ψ (A.ι (N.κ c))).graph) (low : ∀ z, S.IsSample (n, n) z → h.Low tripleUltrafilter t δ (ψ (N.Φ z)).graph)
    (dims : ∀ i, dim M (deg i + o + T.deg (n, n)) < (r + Mx.rk (R _ (G.isConvex i)).P) * area (n, n)) 
    (more : ∀ i, dim M (deg i + u + o + T.deg (n, n)) < (r + Mx.rk (R (deg i + u) ((G.isConvex i).add cv)).P) * area (n, n)) {x s} (polar : G.IsPolar u x s) :
    h.Low tripleUltrafilter t (card ρ ^ 2 * (18 * (δ + r))) (ψ (A.ι x)).graph := by
  have zero : h.Low tripleUltrafilter t 0 (0 : Op (Maass.FieldUltrapower tripleUltrafilter Ω)).graph := .const t0 (by simpa only [map_zero] using const 0)
  have sum {α : Type} [Fintype α] {x : α → Op (Maass.FieldUltrapower tripleUltrafilter Ω)} {ε} {m : ℕ} (p : 0 ≤ ε) (l : card α ≤ m) (k : ∀ i, h.Low tripleUltrafilter t ε (x i).graph) : h.Low tripleUltrafilter t (m * ε) (∑ i, x i).graph := by
    refine .mono (δ := (Finset.univ : Finset α).card * ε) (by gcongr; exact l) le_rfl ?_
    induction (Finset.univ : Finset α) using Finset.cons_induction with
    | empty => simpa only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty] using zero
    | cons a s _ ih => rw [Finset.sum_cons, ← sub_neg_eq_add, ← zero_sub]; exact ((k a).sub (zero.sub ih)).mono (by simp; linarith) le_rfl
  have conj {E α β γ δ : Type} [Ring E] [Fintype β] [Fintype γ] (χ : E →+* Op (Maass.FieldUltrapower tripleUltrafilter Ω)) (U : Matrix α β E) (x : Matrix β γ E) (V : Matrix γ δ E) {ε} {m : ℕ} (p : 0 ≤ ε)
      (b : card β ≤ m) (c : card γ ≤ m) (i j) (u : ∀ a, K.upow tripleUltrafilter (χ (U i a)).graph) (v : ∀ a, K.upow tripleUltrafilter (χ (V a j)).graph) (k : ∀ a b, h.Low tripleUltrafilter t ε (χ (x a b)).graph) :
      h.Low tripleUltrafilter t (m ^ 2 * ε) (χ ((U * x * V) i j)).graph := by
    simp only [Matrix.mul_apply, map_sum, map_mul]
    exact (sum (by positivity) c fun _ => (sum (by positivity) b fun _ => (IsGeneric.Low.const t0 (u _)).mul (k _ _)).mul (.const t0 (v _))).mono (le_of_eq (by ring)) le_rfl
  have step {a b c ε} {y : Matrix (Fin a) (Fin b) (Up F)} {z : Matrix (Fin a) (Fin c) (Up F)} (f : S.Frac (n, n) r y z) (u : b ≤ 1) (v : c ≤ 1)
      (k : 0 ≤ ε ∧ ∀ i j, h.Low tripleUltrafilter t ε (ψ (N.Φ (z i j))).graph) : 0 ≤ ε + 2 * (δ + r) ∧ ∀ i j, h.Low tripleUltrafilter t (ε + 2 * (δ + r)) (ψ (N.Φ (y i j))).graph := by
    refine ⟨by linarith [k.1], fun i j => ?_⟩
    obtain ⟨q, p, x, w, e, l⟩ := f
    obtain rfl := u.antisymm j.pos
    obtain rfl := Subsingleton.elim j 0
    replace e := congrFun₂ e i 0
    replace l := l.trans (Mx.rk_le_sum q)
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, rkOf_field] at e l
    refine low_ratio (ε := (1 : ℕ) * (δ + ε)) (low _ (x 0 0)) ?_ (by rw [norm_hom ψ, N.norm_Φ]; push_cast; linarith)
    rw [← map_mul, ← map_mul, e]; simp only [map_sum, map_mul]; exact sum (add_nonneg δ0 k.1) (by simpa) fun _ => (k.2 ..).mul (low _ (w ..))
  have entry {i j : Deg H} {s} (m : Joins j i s) (oj : k j ≤ 1) (oi : k i ≤ 1) (dj : dim M (j + o + T.deg (n, n)) < (r + Mx.rk (R _ m.1).P) * area (n, n))
      (di : dim M (i + o + T.deg (n, n)) < (r + Mx.rk (R _ m.2).P) * area (n, n)) (a b) : h.Low tripleUltrafilter t (6 * (δ + r)) (ψ (A.ι ((Sites.inner R).act j i s a b))).graph := by
    obtain ⟨_, _, x, y, z⟩ := NearSectionPair.exists_chain (R _ m.1).1.1 (R _ m.2).1.1 ((m.isFree T o).maps M) dj di
    obtain ⟨p, k⟩ := step x oj oj (step y oj oi (step z oi oi ⟨le_rfl, fun _ _ => .const t0 (const _)⟩))
    rw [show A.ι _ = N.Φ _ from congrFun₂ (Sites.ι_act R m) a b]
    rw [Sites.Row.mat, sec_eq _ _ (m.isFree T o)]
    exact (conj (ψ.comp N.Φ) ((R _ m.2).U.map (emb _ (Up F))) _ ((R _ m.1).V.map (emb _ (Up F))) p ((Fintype.card_fin _).trans_le oi) ((Fintype.card_fin _).trans_le oj) a b
      (fun _ => const _) (fun _ => const _) k).mono (by push_cast; linarith) le_rfl
  have few : card (Σ i, Fin ((Sites.inner R).n (deg i))) ≤ card ρ := by simpa using! Finset.sum_le_sum (s := .univ) fun i _ => one i
  have unit {x} (m : x ∈ Set.range (Sites.inner R).κ) : K.upow tripleUltrafilter (ψ (A.ι x)).graph := m.elim fun c e => e ▸ fold c
  rw [← G.sum_tile x]
  refine conj (ψ.comp A.ι.toRingHom) G.U _ G.V (by positivity) few few () () (unit <| G.const · |>.1) (unit <| G.const · |>.2) fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  obtain ⟨W, inv⟩ := inj i
  have := Fin.subsingleton_iff_le_one.2 (show (Sites.inner R).n _ ≤ 1 from one i)
  have := Fin.subsingleton_iff_le_one.2 (show (Sites.inner R).n _ ≤ 1 from two i)
  have fix := congrFun₂ (G.one_tile x i j) a b
  replace inv := congrFun₂ inv a a
  rw [Matrix.mul_apply] at inv fix; rw [Fintype.sum_subsingleton _ a, ← inv] at fix; rw [Matrix.of_apply]
  obtain _ | ⟨⟨c⟩⟩ := isEmpty_or_nonempty (Fin ((Sites.inner R).n (deg i + u)))
  · rw [← fix, Fintype.sum_empty, zero_mul]; exact (show h.Low tripleUltrafilter t 0 _ by rwa [map_zero]).mono (by positivity) le_rfl
  have val := congrFun₂ (polar i j).2 c b
  rw [Fintype.sum_subsingleton _ c] at inv fix; rw [Matrix.mul_apply, Fintype.sum_subsingleton _ a] at val
  have first := entry (polar i j).1 (one j) (two i) (dims j) (more i) c b
  have last := entry (.one (G.isConvex i)) (one i) (one i) (dims i) (dims i) a a
  rw [← val, map_mul, map_mul] at first; rw [← inv, map_mul, map_mul] at last
  exact (low_left (entry (G.joins_pole cv pos i) (one i) (two i) (dims i) (more i) c a) first last (by simp only [← map_mul, fix])).mono (by linarith) le_rfl

end FormsAsCovers.Summit.Prime.Yoneda
