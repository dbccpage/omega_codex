import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.EigenvalueTheorem

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Topology
open scoped ENNReal NNReal

variable {L K : Lin} [Tensor L] [Tensor K] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {R S : Set Site} {g : ℕ → Perm Site}

def kron (a : L.Map ι κ) (b : L.Map μ ν) : L.Map (ι × μ) (κ × ν) := (a.left ν).comp (b.right ι)

theorem rk_kron {a : L.Map ι κ} {b : L.Map μ ν} (i : Indep a.graph b.graph) : rk (kron a b).range = rk a.range * rk b.range := by
  obtain ⟨S, p, q⟩ := i
  have e := (a.left ν).rk_exact (tens ⊤ b.range)
  rw [tens_inf_left_ker, top_inf_eq, rk_tens ⟨S, Class.HasMap.preimage p (Class.bot _), Class.HasMap.image q (Class.top _)⟩, top_tens, rk_right,
    ← Lin.Map.image_right, ← Lin.Map.image_comp, right_top, ← a.rk_ker_add_range] at e
  unfold kron; linarith

def Word (ι : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => ι × Word ι n

instance Word.finite : ∀ n, Finite (Word ι n)
  | 0 => inferInstanceAs (Finite Unit)
  | n + 1 => have := Word.finite n; inferInstanceAs (Finite (ι × Word ι n))

def tensPow (g : ℕ → Perm Site) (a : L.Map ι κ) : ∀ n, L.Map (Word ι n) (Word κ n)
  | 0 => (1 : L.Map Unit Unit)
  | n + 1 => kron ((perm (g n)).onMap a) (tensPow g a n)

theorem rel_tensPow {φ : OpHom L K} {a : L.Map ι κ} {b} (h : ∀ n, φ.Rel ((perm (g n)).onMap a) ((perm (g n)).onMap b)) : ∀ n, φ.Rel (tensPow g a n) (tensPow g b n)
  | 0 => OpHom.Rel.one (ι := Unit)
  | n + 1 => φ.comp (h n).left (rel_tensPow h n).right

theorem rk_tensPow (c : Copies R S g) {a : L.Map ι κ} (o : On S a.graph) (n) : rk (tensPow g a n).range = rk a.range ^ n := by
  suffices (∀ m ≥ n, (On (g m '' S)ᶜ).HasMap (tensPow g a n)) ∧ rk (tensPow g a n).range = rk a.range ^ n from this.2
  induction n with
  | zero => exact ⟨fun _ _ => Class.HasMap.one (ι := Unit), show rk (1 : L.Map Unit Unit).range = _ by simp⟩
  | succ n ih =>
    have p : On (g n '' S) ((perm (g n)).onMap a).graph := by rw [← Hom.map_graph]; exact On.image o _
    refine ⟨fun m l => (Class.HasMap.left (On.compl p (c.pairwise (by omega)))).comp (ih.1 m (by omega)).right, (rk_kron ⟨_, p, ih.1 n le_rfl⟩).trans ?_⟩
    rw [ih.2, pow_succ', ← graph_map_snd, ← Hom.map_graph, ← Hom.map_map, Emb.rk_eq, graph_map_snd]

variable [ValuedField K] {J : Type} [Countable J] {ι κ : J → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)]

theorem exists_eigenvalue_rk (cR : R.Countable) (inf : R.Infinite) (copies : Copies R S g) {a : ∀ j, K.Map (ι j) (κ j)} (o : ∀ j, On (R ∪ S) (a j).graph)
    (fin : ∀ j, poleLen (a j).graph ≠ ∞) (comm : ∀ i j, Commuting R (a i).graph (a j).graph) {r : J → ℝ} (r0 : ∀ j, 0 ≤ r j)
    (rank : ∀ j n, rk (tensPow g (a j) n).range ≤ r j ^ n) {c : J → ℝ≥0} {C : ℝ≥0∞} (top : C ≠ ∞) (sum : ∑' j, c j * poleLen (a j).graph < C) :
    ∃ (x : Eigenvalue K R) (b : ∀ j, x.Ω.Map (ι j) (κ j)), (∀ j, x.hom.Rel (a j) (b j) ∧ rk (b j).range ≤ r j) ∧ ∑' j, c j * poleLen (b j).graph ≤ C := by
  obtain ⟨ε, e0, eC⟩ : ∃ ε ≠ 0, ∑' j, c j * poleLen (a j).graph + ε + ε = C :=
    ⟨(C - ∑' j, c j * poleLen (a j).graph) / 2, by simpa [tsub_eq_zero_iff_le] using sum, by rw [add_assoc, ENNReal.add_halves, add_tsub_cancel_of_le sum.le]⟩
  obtain ⟨η, η0, small⟩ := ENNReal.exists_pos_sum_of_countable e0 (J × ℕ)
  let s (p : J × ℕ) := r p.1 + 1 / (p.2 + 1)
  have lt p : r p.1 < s p := lt_add_of_pos_right _ (by positivity)
  have s0 p := (r0 _).trans_lt (lt p)
  choose N large using fun p => (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (r0 p.1) (s0 p).le) ((div_lt_one (s0 p)).2 (lt p))).const_mul
    (p.2 : ℝ)).eventually_lt_const (show _ < (η p : ℝ) by simpa using η0 p)).exists
  let u (p : J × ℕ) := tensPow g (a p.1) (N p)
  have mem (P : OpRing K) (p) (h : ∀ n, P.Mem ((perm (g n)).onMap (a p.1))) : P.Mem (u p) := (rel_tensPow (φ := P.id) (fun n => ⟨h n, rfl⟩) _).1
  have fin' p : poleLen (u p).graph ≠ ∞ := mem (tame K) p fun _ => (poleLen_onMap_perm ..).trans_ne (fin _)
  have : ∀ i, Finite (Sum.elim ι (fun p : J × ℕ => Word (ι p.1) (N p)) i) := by rintro (_ | _) <;> dsimp <;> infer_instance
  have : ∀ i, Finite (Sum.elim κ (fun p : J × ℕ => Word (κ p.1) (N p)) i) := by rintro (_ | _) <;> dsimp <;> infer_instance
  let A : ∀ i, K.Map (Sum.elim ι (fun p : J × ℕ => Word (ι p.1) (N p)) i) (Sum.elim κ (fun p : J × ℕ => Word (κ p.1) (N p)) i) := Sum.rec a u
  have all {μ : Type} [Finite μ] {Z : K.Sub μ} (h : ∀ j, Commuting R (a j).graph Z) : ∀ i, Commuting R (A i).graph Z := Sum.rec h fun p =>
    mem (commutant cR fun Z => ∀ j, Commuting R (a j).graph Z) p (fun n _ _ _ h => by simpa using (h p.1).perm (copies.fix n)) h
  obtain ⟨x, b, rel, le⟩ := Eigenvalues.out A (Sum.elim c 0) (Sum.elim 0 fun p => (p.2 / s p ^ N p).toNNReal) cR inf e0 (Sum.rec fin fin') fun i j => by
    simpa only [Emb.rk_eq, Lin.Map.rk_graph] using (Commuting.iff_eventually cR).1 (all (fun k => (all (comm · k) j).symm) i)
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable] at le
  have w₁ (P Q : ℝ≥0∞) : P + (0 : ℝ≥0) * Q = P := by simp
  have w₂ (p : J × ℕ) (P : ℝ≥0∞) (t) : (0 : ℝ≥0) * P + (p.2 / s p ^ N p).toNNReal * ENNReal.ofReal t = .ofReal (p.2 * (t / s p ^ N p)) := by
    have := s0 p
    rw [mul_div_left_comm, mul_comm t, ENNReal.ofReal_mul (by positivity)]; simp [ENNReal.ofReal]
  replace le : ∑' j, c j * poleLen (b (.inl j)).graph + ∑' p : J × ℕ, ENNReal.ofReal (p.2 * (rk (b (.inr p)).range / s p ^ N p)) ≤ C := by
    refine (congrArg₂ (· + ·) (tsum_congr fun _ => w₁ ..) (tsum_congr fun _ => w₂ ..)).ge.trans (le.trans (le_trans ?_ eC.le))
    refine add_le_add (add_le_add (tsum_congr fun _ => w₁ ..).le (le_trans (ENNReal.tsum_le_tsum fun p => (w₂ ..).trans_le ?_) small.le)) le_rfl
    have := s0 p
    exact ENNReal.ofReal_le_coe.2 (le_trans (by rw [div_pow]; gcongr; exact rank ..) (large p).le)
  refine ⟨x, fun j => b (.inl j), fun j => ⟨rel (.inl j), ?_⟩, le_self_add.trans le⟩
  obtain ⟨v, e, k⟩ : ∃ v : x.Ω.Map (ι j) (κ j), rk (b (.inl j)).range = rk v.range ∧ x.hom.Rel (a j) v := ⟨_, rfl, rel (.inl j)⟩
  refine e.trans_le (ge_of_tendsto (f := fun n => s (j, n)) (x := .atTop) (by simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (r j))
    ((tendsto_natCast_atTop_atTop.eventually_gt_atTop C.toReal).mono fun n l => ?_))
  have h := (ENNReal.ofReal_le_iff_le_toReal top).1 ((ENNReal.le_tsum (j, n)).trans (le_add_self.trans le))
  rw [show rk (b (.inr (j, n))).range = _ from (congrArg (rk ·.range) (x.hom.unique (rel (.inr (j, n))) (rel_tensPow (fun n => x.map_perm (copies.fix n) k) _))).trans
    (rk_tensPow copies (x.on k (o j)) _)] at h
  have := s0 (j, n)
  contrapose! l
  exact (le_mul_of_one_le_right n.cast_nonneg ((one_le_div (by positivity)).2 (by gcongr))).trans h

end RankTwoForms.Eigen
