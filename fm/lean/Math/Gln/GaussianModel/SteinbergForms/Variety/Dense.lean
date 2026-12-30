import Gln.GaussianModel.SteinbergForms.Variety.FunctionField

namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Generation SteinbergForms.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {T T' : Frame Ω G P} {ψ A B : Cell G}
  {s : Set P} {ε : ℝ}

class Ground.Pointed (F : S.Ground) : Prop where
  out : ∃ᶠ x in S.generic, F.Rational x

theorem eventually_rk_inf_K (w : S.Wide T ψ) (X y) (p : 0 < ε) : ∀ᶠ x in S.generic, rk (X ⊓ T.K x ψ) ≤ rk (X ⊓ T.K y ψ) + ε :=
  ((S.isMeet_pow w X).eventually_le p).mono fun _ h => by simpa using h y

theorem eventually_rk_inf_sup (w : S.Wide T A) (w' : S.Wide T' B) (d : Disjoint T.sites T'.sites) (X y) (p : 0 < ε) :
    ∀ᶠ x in S.generic, rk (X ⊓ (T.K x A ⊔ T'.K x B)) ≤ rk (X ⊓ (T.K y A ⊔ T'.K y B)) + ε := by
  obtain ⟨n, g, φ, f, e⟩ := S.exists_fitting_pieces w
  obtain ⟨n', g', φ', f', e'⟩ := S.exists_fitting_pieces w'
  let I := Fin (n + 1) × Fin (n' + 1)
  let L : I ⊕ I → Frame Ω G P := Sum.elim (fun i => T.translate (g i.1)) fun i => T'.translate (g' i.2)
  let α : I ⊕ I → Cell G := Sum.elim (φ ·.1) (φ' ·.2)
  let M (x) := Lin.Sub.pi fun i : I => T.K x (g i.1 • φ i.1) ⊔ T'.K x (g' i.2 • φ' i.2)
  let a : Mat ((I ⊕ I) × Unit) (I × Unit) := .pull (fun p => (.inl p.1, p.2)) + .pull fun p => (.inr p.1, p.2)
  let b : Mat Unit (I × Unit) := .pull Prod.snd
  have image (x) : (block L α x).map a = M x := by
    refine le_antisymm (map_le_iff.2 fun v m => Lin.Sub.mem_comap.2 (Lin.Sub.mem_pi.2 fun i => Lin.Sub.mem_sup.2
      ⟨_, Lin.Sub.mem_pi.1 m (.inl i), _, Lin.Sub.mem_pi.1 m (.inr i), by ext; simp [a]⟩)) fun v m => ?_
    choose r hr t ht h using fun i => Lin.Sub.mem_sup.1 (Lin.Sub.mem_pi.1 m i)
    exact Lin.Sub.mem_map.2 ⟨fun p => Sum.elim r t p.1 p.2, Lin.Sub.mem_pi.2 (Sum.forall.2 ⟨hr, ht⟩),
      funext fun p => by simpa [a] using congrFun (h p.1) p.2⟩
  have rank (x) : rk (M x) = rk (M y) := by
    simp only [M, rk_pi]; refine sum_congr rfl fun i _ => ?_
    have r (x) := rk_sup_add_inf ((T.translate (g i.1)).K x (φ i.1)) ((T'.translate (g' i.2)).K x (φ' i.2))
    simp only [(indep_K (T := T.translate _) (T' := T'.translate _) d ..).rk_inf, S.rk_K ((f _).translate _), S.rk_K ((f' _).translate _)] at r
    exact add_right_cancel ((r x).trans (r y).symm)
  have meet (x) : rk (M x ⊓ X.map b) = rk (X ⊓ (T.K x A ⊔ T'.K x B)) := by
    have s {X X' Q : Ω.Sub Unit} (a : Indep X Q) (b : Indep X' Q) : X ⊓ X' ⊔ Q = (X ⊔ Q) ⊓ (X' ⊔ Q) := by simpa using inf_sup_pow a b
    have k (A) := e' (T'.K x · ⊔ T.K x A) fun _ _ => by simp only [K_sup]; exact s (indep_K d ..).symm (indep_K d ..).symm
    rw [inf_comm, ← Lin.Sub.map_inf_comap, rk_map_eq fun v _ z => funext fun p => by simpa [b] using congrFun z ((0, 0), p),
      e (T.K x · ⊔ T'.K x B) fun _ _ => by simp only [K_sup]; exact s (indep_K d ..) (indep_K d ..)]
    refine congrArg (fun Y => rk (X ⊓ Y)) ?_
    simp only [M, sup_comm (T.K x _), k]; ext; simp [b, I]
  have w : ∀ i, S.Fits (L i) (α i) := Sum.forall.2 ⟨fun _ => (f _).translate _, fun _ => (f' _).translate _⟩
  filter_upwards [(S.isMeet_block (w · |>.toWide) ((X.map b).comap a)).eventually_le p] with x h
  have k (x) := excess_comap₅ a (block L α x) (X.map b)
  simp only [image, excess_eq_rank_sub_rank_inf₂, meet] at k
  linarith [h y, k x, k y, rank x, S.rk_block_eq w x y]

theorem eventually_rk_inf_box (w : S.Wide T ψ) (w' : S.Wide T' ψ) (d : Disjoint T.sites T'.sites) (i : InGraphs ψ A B) (X y) (p : 0 < ε) :
    ∀ᶠ x in S.generic, rk (X ⊓ T.box T' x A B) ≤ rk (X ⊓ T.box T' y A B) + ε := by
  obtain rfl | a := eq_or_ne A 0
  · simp [p.le]
  obtain rfl | b := eq_or_ne B 0
  · simp [p.le]
  have e (x) : T.box T' x A B = T.space ⊓ T'.space ⊓ (T.K x A ⊔ T'.K x B) := by
    rw [inf_comm, ← inf_assoc, sup_inf_assoc_of_le _ (T.K_le ..), sup_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (T'.K_le ..)), sup_comm,
      inf_comm _ T.space, Frame.box]
  have peak {ψ A B : Cell G} (i : InGraphs ψ A B) (a : A ≠ 0) : S.bound • B.peak ≤ S.bound • ψ.peak :=
    have ⟨_, _, p⟩ := Cell.ne_zero.1 a
    smul_le_smul_of_nonneg_left (Cell.peak_le ψ.peak_nonneg fun _ _ q => (le_add_of_nonneg_left (Cell.pos p).le).trans (Cell.le_peak (i _ _ _ _ p q)))
      S.bound_pos.le
  simp only [e, ← inf_assoc X (T.space ⊓ T'.space)]
  exact eventually_rk_inf_sup ⟨w.mem, (peak (inGraphs_star.2 i) b).trans (by simpa using w.wide)⟩ ⟨w'.mem, (peak i a).trans w'.wide⟩ d _ y p

theorem exists_move_points (q : ∃ᶠ x in S.generic, x ∈ s) {n} {Z : Fin n → P → Ω.Sub Unit}
    (h : ∀ j X y, ∀ ε > 0, ∀ᶠ x in S.generic, rk (X ⊓ Z j x) ≤ rk (X ⊓ Z j y) + ε) (X) (y : Fin n → P) (p : 0 < ε) :
    ∃ x : Fin n → s, rk (X ⊓ univ.inf fun j => Z j (x j)) ≤ rk (X ⊓ univ.inf fun j => Z j (y j)) + ε := by
  induction n generalizing X ε with
  | zero => simp [p.le]
  | succ n ih =>
    obtain ⟨x, a⟩ := ih (fun j => h j.succ) (X ⊓ Z 0 (y 0)) (y ·.succ) (half_pos p)
    obtain ⟨z, m, b⟩ := (q.and_eventually (h 0 (X ⊓ univ.inf fun j => Z j.succ (x j)) (y 0) _ (half_pos p))).exists
    use Fin.cons ⟨z, m⟩ x
    simp only [inf_right_comm X (univ.inf _)] at b
    simp only [Fin.univ_succ, inf_cons, inf_map, ← inf_assoc, Function.comp_def, Function.Embedding.coeFn_mk, Fin.cons_succ, Fin.cons_zero]
    linarith

theorem Ground.frequently_generic (F : S.Ground) (h : ∀ T ∈ F.frames, ∃ᶠ α in G.thin, ⨅ x ∈ s, T.K x α = ⊥) : ∃ᶠ x in S.generic, x ∈ s := fun n => by
  obtain ⟨C, k⟩ := S.excess_special_le n
  obtain ⟨T, m, e⟩ := F.exists_frame (w := fun _ => |C| + 1) fun _ => by positivity
  obtain ⟨α, h, k⟩ := ((h T m).and_eventually k).exists
  specialize k T (F.subset m)
  simp only [Set.mem_ofPred_eq, not_not, h, excess_bot₂, e, Width.least_const] at k
  rw [le_mul_iff_one_le_left T.rk_pos, one_le_div (by positivity)] at k
  linarith [le_abs_self C]

theorem Var.frequently_orbit (v : S.Var) {I : Type*} {g : I → G} {y : P} (h : ∃ᶠ x in S.generic, ∃ i, g i • y = x) :
    ∃ᶠ x in S.generic, ∃ i, g i • v.pt = x := by
  refine v.frequently_generic (s := .range (g · • v.pt)) fun T m => (Cell.thin_ne_zero.and (S.thin_fits (v.subset m))).frequently.mono fun α ⟨z, f⟩ => ?_
  have e := S.iInf_K_generic (s := .range (g · • y)) f.mem h z
  rw [iInf_range] at e ⊢
  obtain ⟨_, i, -⟩ := h.exists
  have t := (Continuous.tendsto' (f := fun X => rk (T.space ⊓ X)) (by fun_prop) _ 0 (by simp [e])).comp (tendsto_finsetInf fun i => T.K (g i • y) α)
  refine rk_eq_zero.1 ((rk_nonneg _).antisymm' (ge_of_tendsto' t fun s => ?_))
  have w : S.Wide T (s.sup fun i => α.about (g i)) := ⟨f.mem, (smul_le_smul_of_nonneg_left (Cell.peak_le α.peak_nonneg fun _ _ k =>
    let ⟨_, _, k⟩ := Cell.mem_finsetSup.1 k; Cell.le_peak (Cell.mem_about.1 k)) S.bound_pos.le).trans f.wide⟩
  have l := v.rk_block_inf_le (fun _ : Unit => m) (fun _ => w) v.const.top y
  simp only [inf_top_eq, block, rk_pi, Fintype.sum_unique, K_finsetSup, ← K_smul] at l
  exact (rk_mono (le_inf (iInf_le_of_le i (T.K_le ..)) (Finset.le_inf fun i _ => iInf_le _ i))).trans l

end SteinbergForms.Variety
