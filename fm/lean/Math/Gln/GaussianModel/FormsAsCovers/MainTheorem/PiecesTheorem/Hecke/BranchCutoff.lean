import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.SmallPatch

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open Grand Grand.𝔸 FormsAsCovers.Tube FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Hecke FormsAsCovers.Tests.Cusp FormsAsCovers.Tests.Space NumberField Filter Topology Finset
open Grand.Limit (Divisors)
open MvPolynomial (X)
open scoped Matrix.Norms.Operator
attribute [local irreducible] look view duration age
variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] {G : Good n N}
  {c : P → Chain n} {τ : P → ℝ → ℝ} {f : Lattices n N → ℝ} {σ R : ℝ} {j : ℕ} {U : Ω → ℝ}

theorem log_window (s) : Real.log (absDet (G.windows.u s)) = -(G.codim s * Real.log G.v.asIdeal.absNorm) := by
  have q : (G.v.asIdeal.absNorm : ℝ) ≠ 0 := mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm G.v).ne_bot
  have e := congrArg (Nat.cast (R := ℝ)) (G.add_codim s)
  rw [G.windows.absDet_eq, Real.log_div (pow_ne_zero _ q) (pow_ne_zero _ q), Real.log_pow, Real.log_pow, ← e, Nat.cast_add]; ring

variable (Ω G c τ) in
abbrev WindowCharts (s) := Charts Ω (fun p => inWindow (G.windows.u s) (c p)) (fun p t => τ p (t - Real.log (absDet (G.windows.u s)))) N

omit [NeZero N] [NeZero n] in
theorem main_nonneg (h : Places Ω c τ) (K : Charts Ω c τ N) {i p} (q : 0 < (K.patch i).e p) : 0 ≤ (K.patch i).main p := by
  have s := (K.isChart i).stays q
  have t := h.tropical p (Frame.toGL (here K i p)) (mul_mem i.2 ((K.isChart i).linear q) : _ ∈ frames n)
  rw [view_toGL, position_toGL] at t
  obtain ⟨j, l⟩ := (t s).le
  rw [(K.isChart i).main q, sub_nonneg]
  exact ((le_add_of_nonneg_right (s.age_nonneg _)).trans (le_add_of_nonneg_right (s.mirror.age_nonneg _))).trans l

set_option maxHeartbeats 1600000 in
theorem exists_branch_cutoff (h : IsFibre N c τ (G.S Ω c)) {K : Charts Ω c τ N} {L : ∀ s, WindowCharts Ω G c τ s} (fine : IsFine K) (fines : ∀ s, IsFine (L s))
    (w : IsSmall f σ) (ext : ∀ g, f (lattice N g) ≠ 0 → extent g ≤ R) (w' : IsSmall (hecke G.v j f) (σ + j * Real.log G.v.asIdeal.absNorm)) (dU : U ∈ (space Ω).Div)
    (un : Under τ (G.S Ω c) U (σ + j * Real.log G.v.asIdeal.absNorm)) : ∀ᶠ r : ℝ in atTop, ∃ δ ∈ piecewise (space Ω) (G.S Ω c) (G.S Ω c),
      δ - (total (G.S Ω c) (hecke G.v j f) K - ∑ s with G.codim s = j, total (G.S Ω c) f (L s)) ∈ zero (space Ω) (G.S Ω c) (r • G.Z Ω c - U) ∧
      δ ∈ zero (space Ω) (G.S Ω c) (U - (r + 1) • G.Z Ω c) := by
  rw [sum_subtype (p := (G.codim · = j)) (F := inferInstance) _ (by simp)]
  let J := {s // G.codim s = j}
  have det (s : J) : Real.log (absDet (G.windows.u s)) = -(j * Real.log G.v.asIdeal.absNorm) := by rw [log_window, s.2]
  generalize j * Real.log G.v.asIdeal.absNorm = ρ at *
  have dZ := mem_div (G.flat h.1).1.1
  have pZ (p) : 0 ≤ G.Z Ω c p := (G.nonneg h.1).1 p
  obtain ⟨γ, g, m, hm, ad⟩ := exists_adapted G
  have conj (M : GL (Fin n) ℝ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ a in 𝓝 1, ‖M⁻¹.1 * a * M.1 - 1‖ ≤ δ :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by rwa [mul_one, M.inv_mul, sub_self, norm_zero]) |>.mono fun _ => le_of_lt
  obtain ⟨K', fine', small⟩ := exists_fine (N := G.p * N) h.1 <| eventually_all.2 fun o => eventually_all.2 fun s =>
    (conj (rebase (γ o)).1 K.pos).and (conj ((rebase (γ o)).1 * realGL (g o)) (L s).pos)
  choose R' back using fun s : J => exists_back G s ext
  obtain ⟨R₀, hR⟩ := Finite.exists_le R'
  obtain ⟨I, pa⟩ := fine'.exists_parts (σ + ρ) R₀
  choose o y my eq using fun (s : J) (l : I) => ad s _ (K'.net.chart l).2
  choose z π π' φ cl cl' same pt using fun (s : J) (l : I) => exists_pair G h.1 K (L s) K' w.weight (G.windows.real_eq s) (K'.net.chart l) ⟨_, my s l⟩ (hm (o s l)).1
    (hm _).2 (eq s l) fun a b => small a b _ _
  let v (s l) := K'.atlas.weight (K'.net.chart (l : I)) (K'.net.part l * 1) * φ s l
  have pe {s l p} (q : 0 < (π s l).e p) : 0 < (K'.patch (K'.net.chart l)).e p := (same s l).1 ▸ q
  have pe' {s l p} (q : 0 < (π' s l).e p) : 0 < (K'.patch (K'.net.chart l)).e p := (same s l).2.1 ▸ q
  have ev (s) {l : I} {p} (q : 0 < (K'.patch (K'.net.chart l)).e p) : v s l ((K'.patch (K'.net.chart l)).label p) =
      (K'.net.part l * 1) (K'.point (K'.net.chart l) p) * f ((L s).point ⟨_, my s l⟩ p) :=
    congrArg₂ (· * ·) (Atlas.weight_eq (A := K'.atlas) (K'.net.part_smooth _ (one_mem _)) q) (pt s l p q).1
  clear_value v
  obtain ⟨C, zp⟩ : ∃ C, ∀ p, 0 < G.S Ω c p → (c p).zp (G.p * G.p * (G.p * N)) = C * G.Z Ω c p ∧ (c p).zp (G.p * N) ≤ C * G.Z Ω c p / 3 ∧
      (c p).zp G.p ≤ C * G.Z Ω c p ∧ 0 ≤ C * G.Z Ω c p := (G.exists_zp_eq_mul_fieldAnomaly (NeZero.ne (G.p * G.p * (G.p * N)))).imp fun C k p s => by
    rw [Good.Z, ← k.2 _ (h.fixed p) (h.sharp p) (lt_inf_iff.1 s).1]
    simp only [zParameter_mul (h.sharp p) (NeZero.ne _), h.level p s, true_and]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [(c p).fibreWeight_nonneg G.p]
  have core {s} {l : I} {p} (S : 0 < G.S Ω c p) (q : 0 < (K'.patch (K'.net.chart l)).e p) (ne : v s l ((K'.patch (K'.net.chart l)).label p) ≠ 0) :
      duration (look (view (c p) 1) (here K' (K'.net.chart l) p)) ≤ (K'.patch (K'.net.chart l)).e p + C * G.Z Ω c p := by
    have := (eq_here (in_here q) (by linarith [le_here q]) (K'.net.part_core _ _ (left_ne_zero_of_mul (ev s q ▸ ne)))).1
    obtain ⟨-, _, -, _⟩ := zp p S
    linarith
  have near (s : J) {l : I} {p} (q : 0 < (K'.patch (K'.net.chart l)).e p) : |spot ((L s).point ⟨_, my s l⟩ p) - σ| ≤ 1 / 3 := by
    convert pa.near l.2 q using 2; rw [(pt s l p q).2.2.2.2.1, det]; ring
  have sum (s : J) (p) (S : 0 < G.S Ω c p) (x) (mx : x ∈ frames n) (i : In N (view (inWindow (G.windows.u s) (c p)) 1) x)
      (l : 2 * C * G.Z Ω c p < duration (look (view (inWindow (G.windows.u s) (c p)) 1) x)) (b : |spot (span N x) - σ| ≤ 1 / 3) :
      ∑ l ∈ univ.filter fun l : I => 0 < (K'.patch (K'.net.chart l)).e p, v s l ((K'.patch (K'.net.chart l)).label p) = f (span N x) := by
    trans (∑ l ∈ univ.filter fun l : I => 0 < (K'.patch (K'.net.chart l)).e p, K'.net.part l (K'.point (K'.net.chart l) p)) * f (span N x)
    · rw [sum_mul]
      exact sum_congr rfl fun l q => by replace q := (mem_filter.1 q).2; rw [ev s q, mul_one, point_here (K := L s) i
        (((same s l).2.1 ▸ q : 0 < (π' s l).e p).trans_le ((cl' s l).le p)) (near s q) b]
    obtain e | ne := eq_or_ne (f (span N x)) 0
    · rw [e, mul_zero]
    obtain ⟨_, _, _, _⟩ := zp p S
    obtain ⟨x', mx, sz, i, d, e⟩ := back s _ (h.fixed p) (h.level p S) x mx i (by linarith) ne
    have b : |spot (span (G.p * N) x') - (σ + ρ)| ≤ 1 / 4 := by convert w.spot ne using 2; rw [e, det]; ring
    rw [pa.total i (by linarith) (by linarith), (pa.sum mx (sz.trans (hR s)) b).1, one_mul]
  have A := fine.partition (ι := J × I) (π := fun x => π x.1 x.2) (v := fun x => v x.1 x.2) h w' dU dZ pZ un (3 * C) (fun x => cl x.1 x.2)
    (fun x p q => (pt x.1 x.2 p (pe q)).2.2.2.1 ▸ pa.near x.2.2 (pe q)) (fun x p S q ne => by
      rw [(same _ _).2.2.1] at ne; rw [(pt x.1 x.2 p (pe q)).2.1, (same _ _).1]; linarith [core S (pe q) ne, (zp p S).2.2.2]) fun p S x mx i l b => by
    obtain ⟨_, _, _, _⟩ := zp p S
    obtain ⟨x', mx, e, i', d⟩ := exists_refine (h.fixed p) mx i.1 (NeZero.ne (G.p * G.p * (G.p * N))) (by linarith)
    rw [span_refine i i' (.mul_left (dvd_mul_left ..) _) (h.level p S) e] at b ⊢
    choose y my sh using fun s => exists_shifts mx (G.windows.linear s)
    rw [(exists_windows G.gen G.eq G.mem).choose_spec N G.not_mem _ mx y sh j f,
      sum_subtype (p := (G.codim · = j)) (F := inferInstance) (f := fun s => f (span N (y s))) _ fun s => by have := G.add_codim s; simp only [mem_filter_univ]; omega,
      sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    have k := G.windows.clears (s := s) (s' := s) G.gen G.eq G.mem
    obtain ⟨i, r, -⟩ := (sh s).related (G.windows.real_eq _) k.2.1 k.1 (NeZero.ne _) i' (by rw [view_zParameter]; linarith)
    rw [view_zParameter] at r
    rw [← view_inWindow] at i r
    rw [← sum s p S _ (my s) ⟨i.1, i.2.mono (dvd_mul_left ..)⟩ (by linarith) (by convert b using 2; rw [(sh s).spot, det]; ring), sum_filter]
    exact sum_congr rfl fun l _ => by simp only [(same s l).1, (same s l).2.2.1]
  have B (s : J) := (fines s).partition (U := U) (π := π' s) (v := v s) (h.window (G.windows.linear s)) w dU dZ pZ
    (un.mono fun _ k p t a b => k p _ a (by convert b using 2; rw [det]; ring)) (2 * C) (cl' s) (fun l p q => near s (pe' q)) (fun l p S q ne => by
      rw [(same _ _).2.2.2] at ne; rw [(same _ _).2.1]; linarith [core S (pe' q) ne, (zp p S).2.2.1, (pt s l p (pe' q)).2.2.1])
    (by simpa only [fun l => (same s l).2.1, fun l => (same s l).2.2.2] using sum s)
  obtain ⟨b, un, pb⟩ := (un.and (eventually_ge_atTop 0)).exists
  obtain ⟨a, ⟨A, B⟩, one, l₁, l₂⟩ := (((tendsto_id.const_mul_atTop (r := (6 : ℝ)) (by simp)).eventually (A.and (eventually_all.2 B))).and
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop b).and (eventually_ge_atTop (b * C))))).exists
  have adm (s l p) (S : 0 < G.S Ω c p) (q : 0 < (π s l).e p) (ne : v s l ((π s l).label p) ≠ 0) : U p ≤ a * ((π s l).e p + (π s l).main p + G.Z Ω c p) := by
    have q' := q.trans_le ((cl s l).le p)
    obtain ⟨-, d, -, e₁, e₂, -⟩ := pt s l p (pe q)
    rw [(same _ _).2.2.1] at ne
    have x := core S (pe q) ne
    have y : (K.patch (z s l)).main p = τ p (spot (K.point (z s l) p)) - duration (look _ (here K (z s l) p)) := (K.isChart _).main q'
    rw [← (same s l).1, ← d] at x
    refine (un p _ S (by convert w.spot (right_ne_zero_of_mul (ev s (pe q) ▸ ne)) using 2; rw [e₁, e₂, det]; ring) (h.level p S ▸ h.lt_graph K q')).trans ?_
    rw [(cl s l).main]
    linear_combination b * x - b * y + mul_le_mul_of_nonneg_right l₁ (add_nonneg q.le (main_nonneg h.1 K q')) + mul_le_mul_of_nonneg_right l₂ (pZ p)
  simp only [id] at A B
  have big : 6 * a ≤ 128 * (6 * a) ^ 3 := by linarith [le_self_pow₀ (show 1 ≤ 6 * a by linarith) three_ne_zero]
  generalize 128 * (6 * a) ^ 3 = E at A B big
  filter_upwards [eventually_ge_atTop (E + 2)] with r hr
  let W := ((r + 1) • G.Z Ω c - U) ⊓ G.Z Ω c ⊔ 0
  have dW : W ∈ (space Ω).Div := by unfold W; divisor
  have inner {p} (q : 0 < (r • G.Z Ω c - U) p) : W p = G.Z Ω c p := by have z := pZ p; dsimp [W] at q ⊢; clear * - z q; grind
  have outer {p} (q : 0 < (U - (r + 1) • G.Z Ω c) p) : W p = 0 := by dsimp [W] at q ⊢; clear * - q; grind
  choose t pw fits using fun s l => exists_slant (t := fun i => (m (o s l) i : ℝ) • W) h.div dU dZ one (adm s l) (fun _ => by divisor) fun i p => by
    have : 0 ≤ W p := le_sup_right
    rw [Pi.smul_apply, smul_eq_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left this (mod_cast (hm _).1 i)).trans (sup_le inf_le_right (pZ p))
  replace A := A (U - (r + 1) • G.Z Ω c) (by divisor) (fun x => t x.1 x.2) fun x => fits x.1 x.2 _ (by divisor)
    (fun i => by rw [← cls_eq_zero, cls_smul, cls_congr (D := G.S Ω c ⊓ (U - (r + 1) • G.Z Ω c)) (u := W) (v := 0) fun p q => outer (lt_inf_iff.1 q).2, cls_zero, mul_zero]) _ rfl rfl fun p _ q _ =>
    ⟨⟨((π x.1 x.2).a · p), 0, by simp [outer q, (π _ _).left.le]⟩, ((π x.1 x.2).b · p), 0, by simp [outer q, (π _ _).right.le]⟩
  replace B (s : J) := B s (r • G.Z Ω c - U) (by divisor) (t s) fun l => fits s l _ (by divisor) (fun i => by
      rw [← cls_eq_zero, cls_smul, cls_congr (D := G.S Ω c ⊓ (r • G.Z Ω c - U)) (u := W) (v := G.Z Ω c) fun p q => inner (lt_inf_iff.1 q).2,
        cls_flat ⟨⟨_, (G.flat h.1).1.1, fun _ _ => rfl⟩, _, (G.flat h.1).1.2, fun _ _ => rfl⟩, mul_zero]) _ ((same s l).2.1.trans (same s l).1.symm)
    ((same s l).2.2.2.trans (same s l).2.2.1.symm) fun p _ q e => by
      simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, inner q] using (pt s l p (pe e)).2.2.2.2.2
  have le {x y : ℝ} (l : x ≤ y) : U - y • G.Z Ω c ≤ U - x • G.Z Ω c := fun p => sub_le_sub_left (mul_le_mul_of_nonneg_right l (pZ p)) _
  obtain ⟨δ, pw, e₁, e₂⟩ := exists_glue_two (B := G.S Ω c) (F := r • G.Z Ω c - U) (G := U - E • G.Z Ω c) h.div (by divisor) (by divisor)
    (piecewise_all (sub_piecewise (fine.piecewise h w') (sum_piecewise (I := univ) h.div fun s : J => (fines s).piecewise (h.window (G.windows.linear s)) w)))
    (sub_piecewise (piecewise_all (fine.piecewise h w')) (sum_piecewise (I := univ) h.div fun x : J × I => piecewise_mono (pw x.1 x.2) (le big)))
    (by rw [sub_sub_sub_cancel_left, sub_mem_comm_iff, Fintype.sum_prod_type, ← sum_sub_distrib]; exact sum_mem fun s _ => B s) fun p _ => by
    have : G.S Ω c p ≤ G.Z Ω c p := inf_le_left
    have := mul_le_mul_of_nonneg_right hr (pZ p)
    exact le_or_le_of_add_le_add (by change _ ≤ r * _ - U p + (U p - E * _); linarith)
  replace hr := le (show E ≤ r + 1 by linarith)
  exact ⟨δ, pw, e₁, (Submodule.sub_mem_iff_left _ (zero_mono A (.of_le (le_inf le_rfl hr)))).1 (zero_mono e₂ (.of_le hr))⟩

end FormsAsCovers.Summit.Hecke
