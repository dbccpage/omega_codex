import Gln.GaussianModel.SteinbergRankThree.Surface.GenericRank.Irreducible
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergRankThree.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  (S : Surface Ω G P) {T : ι → Frame Ω G P} {ψ : ι → Profile G} {ε : ℝ} {f g : P → ℝ}

def IsMeet (f : P → ℝ) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Frame Ω G P) (ψ : Fin n → Profile G) (X : _), (∀ i, S.Fits (T i) (ψ i)) ∧ f = fun x => rk (block T ψ x ⊓ X)

theorem isMeet_block (w : ∀ i, S.Wide (T i) (ψ i)) (X) : S.IsMeet fun x => rk (block T ψ x ⊓ X) := by
  obtain ⟨κ, _, L, φ, m, f, h, -⟩ := S.exists_fitting_block w
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨n, fun i => L (e.symm i), fun i => φ (e.symm i), (X.map m).reindex (e.prodCongr (.refl _)), fun _ => f _, funext fun x => ?_⟩
  rw [h, ← rk_reindex (e.prodCongr (.refl _))]; congr 1; ext; simp [block, e.surjective.forall]

theorem isMeet_pow {T ψ} (w : S.Wide T ψ) (Z : Ω.Sub κ) : S.IsMeet fun x => rk (Z ⊓ (T.K x ψ).pow κ) := by
  convert S.isMeet_block (fun _ : κ => w) (Z.reindex (Equiv.prodPUnit κ).symm) using 2 with x
  rw [← rk_reindex (Equiv.prodPUnit κ).symm]; congr 1; ext; simp [block, and_comm]

namespace IsMeet
variable {S}

theorem bddBelow (h : S.IsMeet f) : BddBelow (Set.range f) := by
  obtain ⟨n, T, ψ, X, -, rfl⟩ := h
  exact ⟨0, Set.forall_mem_range.2 fun _ => rk_nonneg _⟩

theorem add (h : S.IsMeet f) (k : S.IsMeet g) : S.IsMeet fun x => f x + g x := by
  obtain ⟨n, T, ψ, X, f, rfl⟩ := h
  obtain ⟨m, L, φ, Y, g, rfl⟩ := k
  obtain ⟨Z, e⟩ := Generic.exists_sum X Y
  simpa [block, e] using S.isMeet_block (T := Sum.elim T L) (ψ := Sum.elim ψ φ) (Sum.forall.2 ⟨fun i => (f i).toWide, fun i => (g i).toWide⟩) Z

theorem exists_add_lt (h : S.IsMeet f) (k : S.IsMeet g) (x y) (p : 0 < ε) : ∃ z, f z + g z < f x + g y + ε := by
  obtain ⟨n, T, ψ, X, f, rfl⟩ := h
  obtain ⟨m, L, φ, Y, g, rfl⟩ := k
  exact S.exists_rk_add_lt f g X Y x y p

theorem eventually_le (h : S.IsMeet f) (p : 0 < ε) : ∀ᶠ x in S.generic, ∀ y, f x ≤ f y + ε := by
  obtain ⟨n, T, ψ, X, f, rfl⟩ := h
  refine mem_iInf_of_mem n <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem f <| mem_iInf_of_mem X <| mem_iInf_of_mem ε <|
    mem_iInf_of_mem p fun x h y => ?_
  have := h y
  simp only [excess_eq_rank_sub_rank_inf₂] at *; linarith [S.rk_block_eq f x y]

theorem tendsto (h : S.IsMeet f) : Tendsto f S.generic (𝓝 (⨅ x, f x)) := by
  have := S.nonempty
  refine tendsto_order.2 ⟨fun a l => .of_forall fun x => l.trans_le (ciInf_le h.bddBelow x), fun a l => ?_⟩
  obtain ⟨y, l⟩ := exists_lt_of_ciInf_lt l
  exact (h.eventually_le (half_pos (sub_pos.2 l))).mono fun x k => by linarith [k y]

end IsMeet

theorem exists_isMeet {s : Set P} (h : s ∈ S.generic) : ∃ f, S.IsMeet f ∧ ∃ ε > 0, ∀ x, f x < (⨅ y, f y) + ε → x ∈ s := by
  have := S.nonempty
  have key {f g} (a : S.IsMeet f) (b : S.IsMeet g) : ⨅ x, f x + g x ≤ (⨅ x, f x) + ⨅ x, g x :=
    le_ciInf_add_ciInf fun x y => le_of_forall_pos_le_add fun ε p =>
      let ⟨z, l⟩ := a.exists_add_lt b x y p; ciInf_le_of_le (a.add b).bddBelow z l.le
  let F : Filter P :=
    { sets := {s | ∃ f, S.IsMeet f ∧ ∃ ε > 0, ∀ x, f x < (⨅ y, f y) + ε → x ∈ s}
      univ_sets := ⟨_, ⟨0, Fin.elim0, Fin.elim0, ⊥, finZeroElim, rfl⟩, 1, one_pos, fun _ _ => trivial⟩
      sets_of_superset := fun ⟨f, a, ε, p, h⟩ l => ⟨f, a, ε, p, fun x k => l (h x k)⟩
      inter_sets := fun ⟨f, a, ε, p, h⟩ ⟨g, b, δ, q, k⟩ => ⟨_, a.add b, _, lt_min p q, fun x l =>
        ⟨h x (by linarith [key a b, ciInf_le b.bddBelow x, min_le_left ε δ]), k x (by linarith [key a b, ciInf_le a.bddBelow x, min_le_right ε δ])⟩⟩ }
  suffices F ≤ S.generic from this h
  simp only [generic, le_iInf_iff, le_principal_iff]
  intro n T ψ f X ε p
  have a : S.IsMeet _ := ⟨n, T, ψ, X, f, rfl⟩
  exact ⟨_, a, ε, p, fun x l y => by simp only [excess_eq_rank_sub_rank_inf₂]; linarith [S.rk_block_eq f x y, ciInf_le a.bddBelow y]⟩

theorem iInf_K_generic {T} (m : T ∈ S.frames) {s : Set P} (h : ∃ᶠ x in S.generic, x ∈ s) {α : Profile G} (z : α ≠ 0) : ⨅ x ∈ s, T.K x α = ⊥ := by
  obtain ⟨g, z⟩ := DFunLike.ne_iff.1 z
  obtain ⟨β, z, f, l⟩ := (thin_ne_zero.and ((S.thin_fits m).and
    (thin_le_profile (ψ := g⁻¹ • α) (by simpa [Divisor.apply_pos] using z)))).exists
  rw [← le_bot_iff, ← S.iInf_K_eq_bot (S.translate_mem m g) z]
  refine le_iInf fun y => inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_forall_pos_le_add fun ε p => ?_))
  obtain ⟨x, a, b⟩ := (h.and_eventually ((S.isMeet_pow (f.translate g).toWide (⨅ x ∈ s, T.K x α)).eventually_le p)).exists
  have e (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext; exact mem_pow.trans ⟨fun h => h (), fun h _ => h⟩
  simp only [e] at b
  exact (rk_mono (le_inf le_rfl (iInf₂_le_of_le x a (T.K_anti x (Divisor.le_def.2 fun u => by simpa using Divisor.le_def.1 l (g⁻¹ * u)))))).trans (b y)

theorem exists_move_generic [Fintype ι] (w : ∀ i, S.Wide (T i) (ψ i)) {s : ι → Set P} (h : ∀ i, ∃ᶠ x in S.generic, x ∈ s i) (x : ι → P) (Z : Ω.Sub κ)
    {ε : ℝ} (p : 0 < ε) : ∃ y : ι → P, (∀ i, y i ∈ s i) ∧
      rk (Z ⊓ (univ.inf fun i => (T i).K (y i) (ψ i)).pow κ) ≤ rk (Z ⊓ (univ.inf fun i => (T i).K (x i) (ψ i)).pow κ) + ε := by
  classical
  induction (univ : Finset ι) using Finset.induction generalizing Z ε with
  | empty => choose y m using fun i => (h i).exists; exact ⟨y, m, by simpa using p.le⟩
  | insert a t n ih =>
    obtain ⟨y, m, l⟩ := ih (Z ⊓ ((T a).K (x a) (ψ a)).pow κ) (half_pos p)
    obtain ⟨z, k, r⟩ := ((h a).and_eventually
      ((S.isMeet_pow (w a) (Z ⊓ (t.inf fun i => (T i).K (y i) (ψ i)).pow κ)).eventually_le (half_pos p))).exists
    refine ⟨Function.update y a z, (Function.forall_update_iff y fun i x => x ∈ s i).2 ⟨k, fun i _ => m i⟩, ?_⟩
    rw [inf_insert, inf_insert, Function.update_self, inf_congr (g := fun i => (T i).K (y i) (ψ i)) rfl fun i j => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem j n)]]
    specialize r (x a)
    rw [inf_right_comm, inf_right_comm _ _ (((T a).K (x a) (ψ a)).pow κ)] at r
    simp only [ShareLe.pow_inf, ← inf_assoc]; linarith

theorem exists_generic_tiles {T} (m : T ∈ S.frames) {s : Set P} (h : ∃ᶠ x in S.generic, x ∈ s) {t : Set (Profile G)} (k : t ∈ thin G) (p : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → P) (α : Fin n → Profile G), (∀ j, x j ∈ s ∧ α j ∈ t) ∧ ∑ j, (α j).area ≤ T.width ^ 2 + ε ∧
      rk (T.space ⊓ univ.inf fun j => T.K (x j) (α j)) ≤ ε := by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨V, v, δ, d, k⟩ := eventually_thin.1 ((S.thin_fits m).and k)
  obtain ⟨n, x, β, a, b, c⟩ := S.exists_plain_list m (lt_min q d)
  obtain ⟨η, η₀, l⟩ := exists_pos_mul_lt q (n * T.unit)
  choose N φ g tile apart lo hi using fun j => (β j).exists_tiles v η₀
  replace k j i := k (φ j i) (tile j i).1 ((subset_tsupport _).trans (tile j i).2.1)
    (Divisor.peak_le.1 (by simpa using (Divisor.peak_mono (tile j i).2.2).trans ((a j).trans (min_le_right ..))))
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ j, Fin (N j))
  replace e := e.symm
  obtain ⟨y, my, r⟩ := S.exists_move_generic (fun i => (k (e i).1 (e i).2).1.toWide) (fun _ => h) (fun i => g (e i).1 (e i).2 • x (e i).1) T.space q
  have u (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext; exact mem_pow.trans ⟨fun h => h (), fun h _ => h⟩
  simp only [u] at r
  have := min_le_left (ε / 3) δ
  refine ⟨M, y, fun i => φ (e i).1 (e i).2, fun i => ⟨my i, (k ..).2⟩, ?_, ?_⟩
  · rw [e.sum_comp fun p => (φ p.1 p.2).area, Fintype.sum_sigma]; linarith [sum_le_sum (s := univ) fun j _ => hi j]
  set W := T.space ⊓ univ.inf fun i => T.K (g (e i).1 (e i).2 • x (e i).1) (φ (e i).1 (e i).2)
  have near j : exc W (T.K (x j) (β j)) ≤ T.unit * η := by
    have : W ≤ T.K (x j) (univ.sup fun i => (φ j i).about (g j i)) := by
      rw [K_finsetSup]
      refine inf_le_inf_left _ (Finset.le_inf fun i _ => ?_)
      rw [← T.K_smul]
      exact (e.surjective.forall (p := fun p => _ ≤ T.K (g p.1 p.2 • x p.1) (φ p.1 p.2))).2
        (fun i => Finset.inf_le (f := fun i => T.K (g (e i).1 (e i).2 • x (e i).1) (φ (e i).1 (e i).2)) (mem_univ i)) ⟨j, i⟩
    refine (excess_mono₃ this le_rfl).trans ((T.exc_le _ (Finset.sup_le fun i _ => (tile j i).2.2)).trans (mul_le_mul_of_nonneg_left ?_ T.unit_pos.le))
    rw [Divisor.finsetSup_eq_sum ((apart j).set_pairwise _), Divisor.area_sum ((apart j).set_pairwise _)]
    simp only [Divisor.area_about]; linarith [lo j]
  replace near := excess_iInf_le_sum near (hasSum_fintype _)
  rw [← inf_univ_eq_iInf] at near
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at near
  linarith [rk_le_rk_add_excess W (T.space ⊓ univ.inf fun j => T.K (x j) (β j)), excess_inf_le₂ W T.space (univ.inf fun j => T.K (x j) (β j)),
    excess_eq_zero₂.2 (inf_le_left : W ≤ _)]

theorem rk_diagonals_inf_le_of_frequently {T₀} (m : T₀ ∈ S.frames) (d : ∀ i, Disjoint T₀.sites (T i).sites) {X} (o : On T₀.sitesᶜ X) {c : ℝ}
    (h : ∀ ε > 0, ∃ᶠ x in S.generic, rk (block T ψ x ⊓ X) ≤ c + ε) : rk (T₀.diagonals T ψ ⊓ X) ≤ c * rk T₀.space := by
  rw [← inf_eq_left.2 ((inf_le_left (b := X)).trans (T₀.diagonals_le_space T ψ))]
  refine (ShareLe.of_forall_pos fun ε p => ?_).rk_le T₀.on_space
  specialize h _ (half_pos p)
  obtain ⟨β, z, k⟩ := (thin_ne_zero.and (thin_shareLe T ψ (half_pos p))).exists
  have n : 0 ≤ c + ε := by obtain ⟨x, l⟩ := h.exists; linarith [rk_nonneg (block T ψ x ⊓ X)]
  rw [← S.iInf_K_generic (s := {x | rk (block T ψ x ⊓ X) ≤ c + ε / 2}) m h z]
  exact .iInf n fun x => .iInf n fun (l : rk (block T ψ x ⊓ X) ≤ c + ε / 2) => (k T₀ d X o x).1.mono (by linarith)

end SteinbergRankThree.Surface
