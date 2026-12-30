import Gln.GaussianModel.RationalPoints.Construction.Family.Rank.Sections
import Gln.GaussianModel.RationalPoints.Construction.Family.Rank.Rational

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Lin.Sub
variable {k : Type} [Field k] [Ground k] {X X' : Type} [Variety k X] [Variety k X'] {ι κ κ' : Type} [Finite ι] [Finite κ] [Finite κ']
  {L : Lin} [Ranked L] [Module k L.M] [Linear k L] {F G : X → L.Sub ι} {p : X} {A : X → Matrix ι κ k} {N : L.Sub κ} {r ε : ℝ}

theorem eventually_all_pos {β : Type*} {l : Filter β} [CountableInterFilter l] {P : ℝ → β → Prop} (h : ∀ ε > 0, ∀ᶠ q in l, P ε q) :
    ∀ᶠ q in l, ∀ ε > 0, ∃ δ ≤ ε, P δ q :=
  (eventually_countable_forall.2 fun n : ℕ => h (1 / (n + 1)) (by positivity)).mono fun _ h _ o =>
    let ⟨n, l⟩ := exists_nat_one_div_lt o; ⟨_, l.le, h n⟩

theorem eventually_eq_limUnder {β : Type*} {l : Filter β} [CountableInterFilter l] [l.NeBot] {f : β → ℝ} (h : ∀ᶠ p in l, ∀ᶠ q in l, f p ≤ f q) :
    ∀ᶠ p in l, f p = limUnder l f := by
  have (r : ℚ) : ∀ᶠ q in l, f q < r → ∃ᶠ p in l, f p < r := eventually_imp_distrib_right.2 id
  obtain ⟨q, a, b⟩ := (h.and (eventually_countable_forall.2 this)).exists
  have e : (fun _ => f q) =ᶠ[l] f := (h.and a).mono fun p h => h.2.antisymm <| le_of_forall_lt_rat_imp_le fun r l =>
    ((b r l).and_eventually h.1).exists.elim fun _ h => h.2.trans h.1.le
  exact (tendsto_const_nhds.congr' e).limUnder_eq ▸ e.symm

omit [Ground k] [Ranked L] in
theorem scalarMap_prod_fromCols (f : Matrix ι κ k) (g : Matrix ι κ' k) (N : L.Sub κ) (N') : (N.prod N').scalarMap₂ (f.fromCols g) = N.scalarMap₂ f ⊔ N'.scalarMap₂ g := by
  rw [Lin.Sub.sup_eq_map, ← scalarMap_scalarProd, ← scalarMap_toK_eq_map (k := k), ← scalarMap_scalarComp]
  congr 1; exact ext_act fun _ => by simp

theorem ZDense.excess_le_add_of_approx {D : Set X} (z : ZDense D) {B : X → Matrix ι κ' k} {N' : L.Sub κ'} (a : ∀ a i, RegularAt (A · a i) p)
    (b : ∀ a i, RegularAt (B · a i) p) (hF : dist (F p) (N.scalarMap₂ (A p)) ≤ ε / 4) (hG : dist (G p) (N'.scalarMap₂ (B p)) ≤ ε / 4)
    (l : ∀ q ∈ D, exc (N.scalarMap₂ (A q)) (F q) ≤ ε / 4 ∧ exc (N'.scalarMap₂ (B q)) (G q) ≤ ε / 4 ∧ rk (G q) = rk (G p) ∧ exc (F q) (G q) ≤ r) :
    exc (F p) (G p) ≤ r + ε := by
  have s (a b c d : L.Sub ι) : rk (a ⊔ b) ≤ rk (c ⊔ d) + (exc a c + exc b d) := by grw [← excess_sup_sup, ← rk_le_rk_add_excess]
  have := z.rk_le (N := N.prod N') (A := fun q => (A q).fromCols (B q)) (p := p) (r := r + rk (G p) + ε / 2) (fun i => Sum.forall.2 ⟨a i, b i⟩) fun q m => by
    obtain ⟨a, b, c, d : _ - _ ≤ r⟩ := l q m
    rw [scalarMap_prod_fromCols]; linarith [s (N.scalarMap₂ (A q)) (N'.scalarMap₂ (B q)) (F q) (G q)]
  rw [scalarMap_prod_fromCols] at this
  rw [exc]; linarith [s (F p) (G p) (N.scalarMap₂ (A p)) (N'.scalarMap₂ (B p)), (excess_le_dist₂ ..).trans hF, (excess_le_dist₂ ..).trans hG]

def ApproxAt (F : X → L.Sub ι) (p : X) : Prop := ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (N : L.Sub κ) (A : X → Matrix ι κ k),
  (∀ a i, RegularAt (A · a i) p) ∧ ∀ᶠ q in near p, dist (F q) (N.scalarMap₂ (A q)) ≤ ε

theorem ApproxAt.rk_le (h : ApproxAt F p) : ∀ᶠ q in general X, rk (F p) ≤ rk (F q) := by
  refine (eventually_all_pos (P := fun ε q => rk (F p) ≤ rk (F q) + ε) fun ε o => ?_).mono fun q h => le_of_forall_pos_le_add (by grind)
  obtain ⟨κ, _, N, A, a, d⟩ := h _ (half_pos o)
  replace d := d.mono fun _ d => abs_le.1 ((abs_rk_sub_le ..).trans d)
  filter_upwards [d.general_of_near, rk_le_general a N] with q b c
  linarith [d.self_of_near.2, b.1]

protected theorem ApproxAt.approxAt_scalarMap (h : ApproxAt F p) {A : X → Matrix κ ι k} (a : ∀ a i, RegularAt (A · a i) p) : ApproxAt (fun q => (F q).scalarMap₂ (A q)) p :=
  fun ε o => let ⟨κ, _, N, _, b, d⟩ := h ε o; ⟨κ, ‹_›, N, _, regularAt_scalarComp a b, d.mono fun _ d => by grw [scalarMap_scalarComp, dist_scalarMap_le, d]⟩

protected theorem ApproxAt.comp {φ : X' → X} {z} (h : ApproxAt F (φ z)) (m : Morphism φ) : ApproxAt (fun q => F (φ q)) z := fun ε o =>
  let ⟨κ, _, N, A, a, d⟩ := h ε o; ⟨κ, ‹_›, N, fun q => A (φ q), fun i j => (a i j).comp m, (m.near z).eventually d⟩

theorem Nodes.exists_mem [Uncountable k] {d} (G : Nodes (X := X) d) {P : Class L} [P.HasScalars k] (pos : 0 < ε) {Z : L.Sub (G.I × ι)} {D : Set X}
    (g : D ∈ general X) (n : ∀ b, G.pt b ∈ D) (h : ∀ q ∈ D, P (F q) ∧ rk (F q) = r ∧ exc (Z.scalarMap₂ (G.ev q)) (F q) ≤ ε)
    (big : formDim d * (r - 2 * ε) ≤ rk Z) : ∃ N, P N ∧ ∀ᶠ q in general X, dist (F q) (N.scalarMap₂ (G.ev q)) ≤ 14 * ε := by
  by_contra! H
  have o : (0 : ℝ) < formDim d := mod_cast formDim_pos d
  have step {q} (m : q ∈ D) (N) : exc Z (N ⊓ (F q).scalarComap (G.ev q)) ≤ exc Z N + ε := by grw [excess_inf_le₂, ← excess_scalarMap_eq_excess_scalarComap, (h q m).2.2]
  suffices ∀ j ≤ formDim d, ∃ N, P N ∧ exc Z N ≤ (formDim d + j) * ε ∧ rk N ≤ formDim d * r - 5 * j * ε by
    obtain ⟨N, -, a, b⟩ := this _ le_rfl
    linarith [rk_le_rk_add_excess Z N, mul_pos o pos]
  intro j l
  induction j with
  | zero =>
    have (s : Finset G.I) : exc Z (s.inf fun b => (F (G.pt b)).scalarComap (G.ev (G.pt b))) ≤ s.card * ε := by
      induction s using Finset.cons_induction with
      | empty => simp [exc]
      | cons b s _ ih => grw [Finset.inf_cons, inf_comm, step (n b), ih]; simp [add_mul]
    refine ⟨_, P.finsetInf fun b _ => P.kcomap (h _ (n b)).1, (this .univ).trans (by simp [G.card]), ?_⟩
    simpa using G.rk_le fun b => (rk_mono (scalarMap_le_iff_le_scalarComap.2 (Finset.inf_le (f := fun b => (F (G.pt b)).scalarComap (G.ev (G.pt b)))
      (Finset.mem_univ b)))).trans (h _ (n b)).2.1.le
  | succ j ih =>
    obtain ⟨N, c, a, b⟩ := ih (by omega)
    obtain ⟨q, far, e, m⟩ := ((H N c).and_eventually ((G.rk_le_general N).and g)).exists
    refine ⟨N ⊓ (F q).scalarComap (G.ev q), P.inf c (P.kcomap (h q m).1), by push_cast; linarith [step m N], ?_⟩
    have l : j * ε ≤ formDim d * ε := by gcongr; omega
    have : r - 4 * ε ≤ rk (N.scalarMap₂ (G.ev q)) := le_of_mul_le_mul_left (by linarith [rk_le_rk_add_excess Z N]) o
    rw [dist_comm, dist_eq_two_mul_excess, excess_scalarMap_eq_excess_scalarComap, excess_eq_rank_sub_rank_inf₂, (h q m).2.1] at far
    push_cast; linarith

theorem exists_forms_mem [Uncountable k] {P : Class L} [P.HasScalars k] (pos : 0 < ε) {d} (a : ∀ a i, IsForm d (A · a i))
    (h : ∀ᶠ q in general X, P (F q) ∧ rk (F q) = r ∧ dist (F q) (N.scalarMap₂ (A q)) ≤ ε) :
    ∃ (d : _) (G : Nodes (X := X) d) (N : _), P N ∧ ∀ᶠ q in general X, dist (F q) (N.scalarMap₂ (G.ev q)) ≤ 14 * ε := by
  obtain ⟨p, -, rfl, l⟩ := h.exists
  obtain ⟨e, g⟩ := exists_formDim_mul_le d (rk_nonneg (N.scalarMap₂ (A p))) pos
  obtain ⟨G, n⟩ := (zDense_of_frequently h.frequently).exists_nodes (d + e)
  obtain ⟨Z, big, s⟩ := G.exists_sections a N p
  refine ⟨_, G, G.exists_mem pos h n (fun q m => ⟨m.1, m.2.1, ?_⟩) (le_trans ?_ big)⟩
  · grw [s q, excess_le_dist₂, dist_comm]; exact m.2.2
  · have l : rk (F p) - 2 * ε ≤ rk (N.scalarMap₂ (A p)) - ε := by linarith [(abs_le.1 ((abs_rk_sub_le ..).trans l)).2]
    grw [l]
    rcases le_total (formDim e : ℝ) (formDim (d + e)) with c | c <;> nlinarith [rk_nonneg (N.scalarMap₂ (A p)), (formDim (d + e)).cast_nonneg (α := ℝ)]

theorem exists_forms_ker [Uncountable k] (pos : 0 < ε) {d} (a : ∀ a i, IsForm d (A · a i)) (N : L.Sub κ) :
    ∃ (d : _) (G : Nodes (X := X) d) (Z : _), ∀ᶠ q in general X, dist (N ⊓ scalarKer (A q)) (scalarMap₂ (G.ev q) Z) ≤ ε := by
  have c := eventually_eq_limUnder (.of_forall (rk_le_general_of_forms a N))
  obtain ⟨p, e⟩ := c.exists
  rw [← e] at c
  obtain ⟨e, g⟩ := exists_formDim_mul_le d (rk_nonneg (N.scalarMap₂ (A p))) pos
  obtain ⟨G⟩ : Nonempty (Nodes e) := inferInstance
  obtain ⟨Z, big, s⟩ := G.exists_ker_sections a ((zDense_of_frequently c.frequently).rk_le_of_forms a fun _ m => Eq.le m)
  refine ⟨e, G, Z, (c.and (G.rk_le_general Z)).mono fun q h => le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (formDim_pos e))⟩
  rw [← rk_kexact (A q) N, h.1] at big
  rw [dist_comm, dist_of_le (s q)]; linarith [h.2]

end GaussianFoundations.Points.Construction
