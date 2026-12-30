import Gln.GaussianModel.Foundations.Lines.Product.Basic

noncomputable section
namespace GaussianFoundations.Lines.Product
open ENNReal
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} {A : Line L r} {j k : Fin 8} {S : Set (N × Fin 8)}
  {X Y Z U V K : L} {c e t u v w ε : ℝ}

def res (A : Line L r) (j k : Fin 8) (c : ℝ) (X : L) : L := span {(r, j)} ⊥ (A.rem j k c X)

theorem lies_res (h : j ≠ k) (m : (r, k) ∈ S) (hX : Lies (insert (r, j) S) X) : Lies S (res A j k c X) := by unfold res; legs
macro_rules | `(tactic| lies_rule) => `(tactic| apply lies_res)

@[gcongr] theorem res_mono (l : X ≤ Y) : res A j k c X ≤ res A j k c Y := span_mono le_rfl (proj_mono l)

theorem res_le (l : A.rem j k c X ≤ V) (hV : Lies {(r, j)}ᶜ V := by legs) : res A j k c X ≤ V := span_le (le_sup_of_le_left l)

variable (h : j ≠ k)
include h

theorem res_sup : res A j k c (X ⊔ Y) = res A j k c X ⊔ res A j k c Y := by
  unfold res Line.rem; rw [proj_sup ((A.isGraph h).isCompl c), span_sup]

theorem res_iSup {ι : Sort*} (X : ι → L) : res A j k c (⨆ n, X n) = ⨆ n, res A j k c (X n) := by
  unfold res Line.rem; rw [proj_iSup ((A.isGraph h).isCompl c), span_iSup]

theorem res_le_of_le (l : X ≤ V) (hV : Lies {(r, j), (r, k)}ᶜ V := by legs) : res A j k c X ≤ V :=
  res_le (Exact.proj_le {(r, j), (r, k)} ((A.isGraph h).isCompl c).disjoint l)

theorem res_inf (hX : Lies {(r, j), (r, k)} X := by legs) (hV : Lies {(r, j), (r, k)}ᶜ V := by legs) :
    res A j k c (X ⊓ V) = res A j k c X ⊓ V := by
  unfold res Line.rem
  rw [Exact.proj_inf {(r, j), (r, k)} ((A.isGraph h).isCompl c).disjoint, span_inf {(r, j), (r, k)}ᶜ]

theorem res_deg : res A j k c ((A.tripod j).deg u ⊓ (A.tripod k).deg v) ≤ (A.tripod k).deg (u + v) :=
  res_le ((((A.isGraph h).rem_total_deg c (le_total_of_eq _ _ rfl)).trans (Graded.total_deg_le _ _ _)).trans inf_le_right)

theorem res_step (a : A.Point) : res A j k c (a.step j u ⊓ a.step k v) ≤ a.step k (u + v - c) := by
  obtain ⟨b, ne⟩ := exists_ne a
  exact res_le (le_x_of_total (a.graded j) (a.graded k) (a := c) (c := u + v) (by legs) proj_le
    (((A.about a b ne.symm).isGraph h).rem_total_x c (le_total_of_eq _ _ rfl)) (by simp))

theorem rem_le_step (a : A.Point) (l : X ≤ a.step j (c + v) ⊔ a.step k v) : A.rem j k c X ≤ a.step k v := by
  obtain ⟨b, ne⟩ := exists_ne a
  exact (proj_mono l).trans (((A.about a b ne.symm).isGraph h).rem_x c v)

theorem le_res_sup (a : A.Point) (l : X ≤ a.step k v) : X ≤ res A j k (2 * ε) X ⊔ a.step k (v + ε) ⊔ a.step j ε := by
  obtain ⟨b, ne⟩ := exists_ne a
  have p : A.diag j k (2 * ε) ⊓ a.step k v ≤ a.step j ε ⊔ a.step k (v + ε) :=
    (((A.about a b ne.symm).isGraph h).inf_x_le _ v).trans (total_le_sup (a.flag j).anti (a.flag k).anti (by linarith))
  have q := le_inf_sup l (rem_le_step h a (c := 2 * ε) (le_sup_of_le_right l))
    ((le_proj_sup ((A.isGraph h).isCompl (2 * ε))).trans (sup_comm ..).le)
  have s : A.rem j k (2 * ε) X ≤ res A j k (2 * ε) X := le_span ..
  order

theorem value_le (a : A.Point) (S : Set (N × Fin 8)) (l : Z ≤ a.step k v) (m : (r, j) ∉ S := by legs) (hY : Lies Sᶜ Y := by legs)
    (hZ : Lies S Z := by legs) : span {(r, j)} (a.step j ε) Y ⊓ Z ≤ res A j k (2 * ε) (Y ⊓ Z) ⊔ a.step k (v + ε) := by
  rw [← span_inf S]
  exact span_le (le_res_sup h a (inf_le_of_right_le l)) (.sup lies_span_compl (by legs))

theorem excess_le_res [Infinite A.Point] (S : Set (N × Fin 8)) (hε : 0 < ε) (ne : U ≠ ⊥) (hu : U ≤ (A.tripod j).deg u)
    (hw : Z ≤ (A.tripod k).deg w) (mj : (r, j) ∉ S := by legs) (mk : (r, k) ∈ S := by legs) (hU : Lies {(r, j)} U := by legs)
    (hZ : Lies S Z := by legs) (hK : Lies (S \ {(r, k)}) K := by legs) :
    excess S Z K ≤ excess S (res A j k (2 * ε) (U ⊓ Z)) K := by
  obtain ⟨a, ha⟩ := exists_value hε hu ne
  obtain ⟨n, hn⟩ := Archimedean.arch w hε
  rw [nsmul_eq_mul] at hn
  have f : IsFlag fun v => a.step k v ⊔ K := ⟨fun _ _ l => sup_le_sup_right ((a.flag k).anti l) K, fun l => by simp [(a.flag k).top l]⟩
  have z : Z ⊓ (a.step k (n * ε) ⊔ K) ≤ K := le_of_disjoint {(r, k)} ((a.graded k).isCompl (n * ε)).disjoint
    (inf_le_of_left_le (hw.trans ((A.tripod k).mono hn))) inf_le_right
  rw [excess_split S Z (le_sup_right (a := a.step k (n * ε))), excess_of_le S z, add_zero]
  refine (excess_le_of_le_layers S (W := res A j k (2 * ε) (U ⊓ Z)) f hε.le n fun v _ _ => ?_).trans
    (excess_mono S le_rfl le_sup_right)
  have p : res A j k (2 * ε) (U ⊓ (a.step k v ⊓ (Z ⊔ K))) ≤ res A j k (2 * ε) (U ⊓ Z) ⊔ K := by
    refine (res_mono (inf_le_inf_left U inf_le_right)).trans ?_
    rw [Exact.sup_inf' S, res_sup h]; exact sup_le_sup_left (res_le_of_le h inf_le_right) _
  have q : U ⊓ (a.step k v ⊓ (Z ⊔ K)) ≤ a.step j ε ⊔ (res A j k (2 * ε) (U ⊓ Z) ⊔ (a.step k (v + ε) ⊔ K)) :=
    (le_res_sup h a (ε := ε) (inf_le_of_right_le inf_le_left)).trans (by order)
  rw [Exact.inf_le_sup_iff {(r, j)}, or_iff_right ha] at q
  exact (le_inf_sup (Y := Z ⊔ K) (inf_le_of_left_le le_sup_left) le_sup_right inf_le_right).trans (sup_le q (by order))

theorem corank_res [Infinite A.Point] (hε : 0 < ε) (ne : U ≠ ⊥) (hu : U ≤ (A.tripod j).deg u) (hU : Lies {(r, j)} U := by legs) :
    excess {(r, k)} ⊤ (res A j k (2 * ε) U) ≤ .ofReal (A.unit * u) := by
  rw [← (A.tripod k).union, excess_iSup_left _ (A.tripod k).mono.directed_le]
  refine iSup_le fun t => ENNReal.le_of_add_le_add_right (a := .ofReal (A.unit * (t - u))) ofReal_ne_top ?_
  have p := excess_le_res (K := ⊥) h {(r, k)} hε ne hu (le_refl ((A.tripod k).deg (t - u)))
  have q : res A j k (2 * ε) (U ⊓ (A.tripod k).deg (t - u)) ≤ (A.tripod k).deg t ⊓ res A j k (2 * ε) U :=
    le_inf (((res_mono (inf_le_inf_right _ hu)).trans (res_deg h)).trans (by simp)) (res_mono inf_le_left)
  have s := (add_le_add le_rfl (p.trans (rank_mono _ q))).trans (excess_add_rank_inf {(r, k)} _ _).le
  simp only [Graded.rank_deg, A.unit_eq] at s
  exact s.trans (le_trans (ofReal_le_ofReal (by linarith)) ofReal_add_le)

theorem le_deg_of_res (hc : 0 < c) (ht : 0 < t) (hw : U ≤ (A.tripod j).deg w)
    (l : res A j k c (U ⊓ (A.tripod k).deg t) ≤ (A.tripod k).deg (e + t - c)) (hU : Lies {(r, j)} U := by legs) :
    U ≤ (A.tripod j).deg e := by
  have g := A.isGraph h
  have low : U ⊓ (A.tripod k).deg t ≤ total (A.tripod j).deg (A.tripod k).deg (e + t) ⊔ A.diag j k c :=
    (le_proj_sup (g.isCompl c)).trans (sup_le_sup_right
      ((le_inf proj_le ((le_span _ _).trans l)).trans (le_total_of_eq _ _ (by ring))) _)
  have step {d} (le : e ≤ d) (m : U ≤ (A.tripod j).deg (d + c)) : U ≤ (A.tripod j).deg d := by
    set R := total (A.tripod j).deg (A.tripod k).deg (d + t)
    have p : U ⊓ (A.tripod k).deg t ≤ (A.tripod j).deg (d + c) ⊓ (A.tripod j).x d ⊔ R := by
      refine (inf_le_inf_right _ (m.trans ((A.tripod j).deg_sup_piece (s := d) (by linarith)).ge)).trans ?_
      rw [Exact.sup_inf {(r, j)}, sup_comm]; exact sup_le_sup inf_le_left (le_total_of_eq _ _ rfl)
    have q : U ⊓ (A.tripod k).deg t ≤ R ⊔ A.diag j k c :=
      low.trans (sup_le_sup_right (monotone_total _ (A.tripod k).mono (by linarith)) _)
    have s := (le_inf_sup q le_sup_left p).trans (sup_le ((inf_comm ..).trans_le (g.piece_total_deg (by simp) le_rfl)) le_rfl)
    refine (A.tripod j).le_deg fun δ hδ => ?_
    have := s.trans (total_deg_le_sup _ _ g.ne (a := d + δ) (b := t - δ) (by linarith))
    exact ((Exact.inf_le_sup_iff {(r, j)}).1 this).resolve_right fun m => by linarith [le_of_deg_le _ ht m]
  obtain ⟨n, hn⟩ := Archimedean.arch (w - e) hc
  replace hw : U ≤ (A.tripod j).deg (e + n • c) := hw.trans ((A.tripod j).mono (by linarith))
  clear hn
  induction n with
  | zero => simpa using hw
  | succ n ih => exact ih (step (le_add_of_nonneg_right (by positivity)) (by rwa [add_assoc, ← succ_nsmul]))

end GaussianFoundations.Lines.Product
