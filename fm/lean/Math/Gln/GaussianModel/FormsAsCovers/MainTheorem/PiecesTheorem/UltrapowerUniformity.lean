import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.WildSubmoduleConjugate

noncomputable section

namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology Steps
open GaussianFoundations.Galois (SitedFieldEmbedding turn)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Maass (FieldUltraproduct ulim)

local notation "𝒰" => hyperfilter ℕ

def IsShort {α : Type} [Lattice α] [Dist α] (W : α → Prop) (D : ℝ) (f : α → α → ℝ) : Prop :=
  ∀ ⦃X Y X' Y'⦄, W X → W Y → W X' → W Y' → X ≤ Y → X' ≤ Y' → f X Y ≤ f X' Y' + D * (dist X X' + dist Y Y')

section
variable {N K : Lin} [Sited N] [Sited K] (Λ : Ultra 𝒰 (fun _ : ℕ => N) K) {W : N.Sub Unit → Prop} {S : Set Site} {ι : Type} [Finite ι]

theorem IsShort.exists_limit {D E f} (h : IsShort W D f) (b : ∀ {X Y}, W X → W Y → X ≤ Y → |f X Y| ≤ E * (rk Y - rk X)) :
    ∃ F : _ → _ → ℝ, ∀ ⦃X Y : ℕ → _⦄, (∀ n, W (X n)) → (∀ n, W (Y n)) → X ≤ Y → Tendsto (fun n => f (X n) (Y n)) 𝒰 (𝓝 (F (Λ.lim X) (Λ.lim Y))) := by
  suffices ∀ A B, ∃ r, ∀ X Y : ℕ → _, ((∀ n, W (X n)) ∧ (∀ n, W (Y n)) ∧ X ≤ Y ∧ Λ.lim X = A ∧ Λ.lim Y = B) → Tendsto (fun n => f (X n) (Y n)) 𝒰 (𝓝 r) by
    choose F k using this; exact ⟨F, fun X Y x y l => k _ _ X Y ⟨x, y, l, rfl, rfl⟩⟩
  intro A B
  by_contra! k
  obtain ⟨X, Y, ⟨x, y, l, rfl, rfl⟩, -⟩ := k 0
  obtain ⟨r, -, (t : Tendsto (fun n => f (X n) (Y n)) 𝒰 (𝓝 r))⟩ := (isCompact_Icc (a := -|E|) (b := |E|)).ultrafilter_le_nhds' ((𝒰).map fun n => f (X n) (Y n)) <|
    mem_map.2 <| univ_mem' fun n => abs_le.1 <| (b (x n) (y n) (l n)).trans <| by
      nlinarith [rk_mono (l n), rk_nonneg (X n), show rk (Y n) ≤ 1 by simpa using rk_mono (le_top (a := Y n)), le_abs_self E, abs_nonneg E]
  obtain ⟨X', Y', ⟨x', y', l', p, q⟩, no⟩ := k r
  refine no (t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa [p, q] using ((Λ.tendsto_dist X X').add (Λ.tendsto_dist Y Y')).const_mul D)))
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (h (x n) (y n) (x' n) (y' n) (l n) (l' n)), sub_le_iff_le_add'.2 (by simpa [dist_comm] using h (x' n) (y' n) (x n) (y n) (l' n) (l n))⟩

theorem exists_above (sup : ∀ {X Y}, W X → W Y → W (X ⊔ Y)) {X : ℕ → _} (x : ∀ n, W (X n)) {B} (l : Λ.lim X ≤ B) :
    (∃ Y : ℕ → _, (∀ n, W (Y n)) ∧ Λ.lim Y = B) → ∃ Y : ℕ → _, (∀ n, W (Y n)) ∧ X ≤ Y ∧ Λ.lim Y = B
  | ⟨Y, y, e⟩ => ⟨fun n => X n ⊔ Y n, fun n => sup (x n) (y n), fun _ => le_sup_left, by simpa [e]⟩

variable [Λ.Termwise]

theorem exists_off_terms (c : S.Countable) {Z : K.Sub ι} (o : On Sᶜ Z) : ∃ V : ℕ → _, (∀ n, On Sᶜ (V n)) ∧ Λ.lim V = Z := by
  obtain ⟨V, -, rfl⟩ := Λ.surjective Z
  obtain ⟨T, l, t, fix⟩ := o
  choose U u f using fun n => Sited.exists_fixed (V n)
  obtain ⟨g, s, d⟩ := Summit.Prime.exists_away t c (Set.countable_iUnion u) (Set.subset_compl_iff_disjoint_right.1 l)
  exact ⟨fun n => perm g (V n), fun n => On.mono (On.image ⟨_, Set.subset_iUnion U n, u n, f n⟩ g) d.subset_compl_left, (UltraOn.Termwise.out g trivial).symm.trans (fix g s)⟩

theorem on_terms {V : ℕ → N.Sub ι} (h : ∀ n, On S (V n)) : On S (Λ.lim V) := by
  choose T l c f using h
  exact ⟨_, Set.iUnion_subset l, Set.countable_iUnion c, fun g s => (UltraOn.Termwise.out g trivial).trans (congrArg _ (funext fun n => f n g fun _ m => s _ (Set.subset_iUnion T n m)))⟩

theorem exists_wild_power {k : Lin} [Tensor k] [Complete k] [Products k] (j : SitedFieldEmbedding k N) (acts : Acts j) (swaps : j.range.Swaps ⊤) :
    ∃ i : SitedFieldEmbedding (Maass.FieldUltrapower 𝒰 k) K, Acts i ∧ i.range.Swaps ⊤ ∧ ∀ {ι : Type} [Finite ι] (X : ℕ → k.Sub ι), i (ulim 𝒰 X) = Λ.lim fun n => j (X n) := by
  obtain ⟨i, h⟩ := (Maass.FieldUltraproduct.ultra 𝒰 fun _ : ℕ => k).exists_emb Λ (fun _ => j.toEmb) fun _ => trivial
  have e {ι : Type} [Finite ι] (X : ℕ → k.Sub ι) : i (ulim 𝒰 X) = Λ.lim fun n => j (X n) := h (Maass.HasLim.out)
  refine ⟨⟨i, fun g X => ?_⟩, fun ι _ X κ _ Y apart => ?_, fun g R c f ι _ X _ ε pos => ?_, e⟩
  · obtain ⟨X, _, rfl⟩ := Maass.exists_ultralimit_eq X
    change i _ = perm g (i _); rw [← Maass.ultralimit_perm, e, e, UltraOn.Termwise.out g trivial]; simp
  · obtain ⟨S, x, y⟩ := apart
    obtain ⟨T, l, c, x⟩ := On.exists_countable x; obtain ⟨U, out, u, y⟩ := On.exists_countable y
    obtain ⟨V, v, rfl⟩ := exists_off_terms Λ c (On.mono y (out.trans (Set.compl_subset_compl.2 l)))
    choose W far w o using fun n => On.exists_countable (v n)
    obtain ⟨X, _, rfl⟩ := Maass.exists_ultralimit_eq X
    choose A a f using fun n => Sited.exists_fixed (X n)
    obtain ⟨g, s, d⟩ := Summit.Prime.exists_away c (Set.countable_iUnion w) (Set.countable_iUnion a) (Set.subset_compl_iff_disjoint_left.1 (Set.iUnion_subset far))
    rw [← On.fixed x s]; change rk ((perm g (i _)).tens _) = rk (perm g (i _)) * _
    rw [e, UltraOn.Termwise.out g trivial]
    refine tendsto_nhds_unique ?_ ((Λ.tendsto_rk fun n => perm g (j (X n))).mul (Λ.tendsto_rk V))
    convert Λ.tendsto_rk fun n => (perm g (j (X n))).tens (V n) using 2 with n
    exacts [((acts (X n)).perm g ⟨_, On.image (j.on ⟨_, Set.subset_iUnion A n, a n, f n⟩) g, On.mono (o n) ((Set.subset_iUnion W n).trans d.subset_compl_right)⟩).symm, by simp]
  obtain ⟨X, -, rfl⟩ := Λ.surjective X
  choose _ m o p near using fun n => swaps g R c f (X := X n) trivial _ (half_pos pos)
  choose Θ _ q using m
  obtain rfl := funext q
  have packing {Φ : k.Sub (Unit ⊕ Unit)} (h : IsPacking (j Φ)) : IsPacking Φ := GaussianFoundations.Galois.SubField.isPacking_of_emb j h
  refine ⟨i (ulim 𝒰 Θ), ⟨_, trivial, rfl⟩, e Θ ▸ on_terms Λ o, (Maass.isPacking_ultralimit fun n => packing (p n)).hom i.toHom, lt_of_le_of_lt ?_ (half_lt_self pos)⟩
  have nat (X : ℕ → N.Sub _) (Y : ℕ → N.Sub ι) : Λ.lim (fun n => turn (X n) (Y n)) = turn (Λ.lim X) (Λ.lim Y) := by
    have k : Λ.lim (fun n => term n (turn (family X) (family Y))) = turn (Λ.lim fun n => term n (family X)) (Λ.lim fun n => term n (family Y)) :=
      Galois.map_turn (Λ.limHom (term ·) fun _ => trivial) (family X) (family Y)
    simpa using k
  simpa [e, nat] using le_of_tendsto' (Λ.tendsto_dist _ _) fun n => (near n).le

end

set_option maxHeartbeats 400000 in
theorem exists_piece_uniform_bound (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {C η : ℝ} (cp : 0 < C) (pos : 0 < η) :
    ∃ n₀, ∃ γ₀ > 0, ∀ γ ∈ Set.Ioc 0 γ₀, ∀ {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] (_ : Emb k₀ k) (j : SitedFieldEmbedding k N),
      SeparablyClosed k → Acts j → j.range.Swaps ⊤ → ∀ (M : Kron k Empty) (a : ℕ → ι → Op k) (mem : ∀ n i, a n i ∈ M.ring) (lies : ∀ n i, Lies (M.sites ∪ M.spare) (a n i))
      {W d} {t b : N.Sub Unit → N.Sub Unit → ℝ} {α c D E : ℝ} {P U}, d ∈ M.ring → Lies (M.sites ∪ M.spare) d → d * d = 0 → M.growth j ⊤ ≤ γ →
      (∀ Y, M.IsWild (.id k) Y → -γ ≤ M.growth j (j Y) ∧ irregularity d ⊥ Y ≤ C * (M.growth j (j Y) + γ)) →
      (∀ n, Kron.IsFirm { M with letter := a n, letter_mem := mem n, letter_lies := lies n } j W d t n₀ γ η α (1 / (n + 1))) → IsShort W D t →
      U.Countable → Disjoint (M.sites ∪ M.spare) U → W P → On (M.sites ∪ U) P → (∀ a ∈ off M.ring U, Keeps (a.map j.toHom) P) →
      letI R := M.sites ∪ M.spare ∪ U
      IsGain R b → IsShort (On Rᶜ ·) E b → (∀ Z Z', On Rᶜ Z → On Rᶜ Z' → Z ≤ Z' → b Z Z' ≤ 0) → 0 < c → M.growth j P + t ⊥ P + c < b ⊥ ⊤ →
      ∃ Y Z Z', M.IsWild j (j Y) ∧ M.growth j (j Y) ≤ 2 * γ ∧ M.IsPiece (j Y) Z Z' ∧ On Rᶜ Z ∧ On Rᶜ Z' ∧ rk Z < rk Z' ∧
        (M.growth j (j Y) + c - α) * (rk Z' - rk Z) + t (j Y ⊓ Z) (j Y ⊓ Z') < 0 ∧
        ∃ g : Laurent.Sym, (∀ s ∈ R, g s = s) ∧ -(4 * γ) * (rk Z' - rk Z) ≤ b (perm g Z) (perm g Z') := by
  obtain ⟨n₀, γ₀, p, H⟩ := exists_bad_piece k₀ ι cp (half_pos pos)
  refine ⟨n₀, γ₀, p, fun γ gp k N _ _ _ _ hard j closed acts swaps M a mem lies W d t b α c D E P U md ld zd top pure firm short cU dU wP oP keeps gain short' neg c0 bad => ?_⟩
  obtain ⟨K, _, Λ, _⟩ := Ultra.exists_sited 𝒰 fun _ : ℕ => N
  obtain ⟨i, acts', swaps', e⟩ := exists_wild_power Λ j acts swaps
  have cS := M.countable.union M.spare_countable
  have f := firm 0
  obtain ⟨T, limT⟩ := short.exists_limit Λ f.bound
  obtain ⟨G, size⟩ := gain.bounded
  obtain ⟨B, limB⟩ := short'.exists_limit Λ size
  let Q : KroneckerSequence (fun _ => k) ι := ⟨fun n => { M with letter := a n, letter_mem := mem n, letter_lies := lies n }, _, _, M.countable, M.spare_countable, M.disjoint,
    fun _ => le_rfl, fun _ => le_rfl, M.l, tendsto_const_nhds⟩
  have graph (x : ℕ → Op k) : ((ultralimitOperator x).map i.toHom).graph = Λ.lim fun n => ((x n).map j.toHom).graph := by simp [graph_ultralimitOperator, e]
  have growth X : Tendsto (fun n => M.growth j (X n)) 𝒰 (𝓝 (Q.lim.growth i (Λ.lim X))) := by
    simp only [Kron.growth, KroneckerSequence.lim_p, KroneckerSequence.lim_q, img_ultra Λ (graph _)]; exact (Λ.tendsto_rk _).sub ((Λ.tendsto_rk _).const_mul _)
  have terms {L : Lin} [Sited L] {i : SitedFieldEmbedding _ L} {Y} (y : Q.lim.IsWild i (i Y)) : ∃ X : ℕ → _, (∀ n, M.IsWild j (j (X n))) ∧ ulim 𝒰 X = Y :=
    let ⟨_, c, d, _, h⟩ := Kron.isWild_emb.1 y; (exists_invariant_terms c h).imp fun _ h => ⟨fun n => .rational c d (on_of_keeps c (h.1 n)) (h.1 n), h.2⟩
  have copy g (X : ℕ → N.Sub Unit) : perm g (Λ.lim X) = Λ.lim fun n => perm g (X n) := UltraOn.Termwise.out g trivial
  have join {S} {X Y : N.Sub Unit} (x : On S X) (y : On S Y) : On S (X ⊔ Y) := by in_class
  have firm' : Q.lim.IsFirm i (fun Y => ∃ X : ℕ → _, (∀ n, W (X n)) ∧ Λ.lim X = Y) (ultralimitOperator fun _ => d) T n₀ γ (η / 2) α := by
    refine ⟨fun ⟨_, x, p⟩ ⟨_, y, q⟩ => ⟨_, fun n => f.inf (x n) (y n), by simp [p, q]⟩, fun ⟨_, x, p⟩ ⟨_, y, q⟩ => ⟨_, fun n => f.sup (x n) (y n), by simp [p, q]⟩,
      fun o => (exists_off_terms Λ cS o).imp fun _ h => ⟨fun n => f.value (h.1 n), h.2⟩, fun y => let ⟨X, x, q⟩ := terms y; ⟨_, fun n => f.rational (x n), q ▸ (e X).symm⟩,
      fun s ⟨X, x, q⟩ => ⟨_, fun n => f.moved s (x n), q ▸ (copy _ X).symm⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨X, x, rfl⟩ w k
      obtain ⟨Y, y, l, rfl⟩ := exists_above Λ f.sup x k w
      exact le_of_tendsto_of_tendsto' (limT x y l).abs (((Λ.tendsto_rk Y).sub (Λ.tendsto_rk X)).const_mul γ) fun n => f.bound (x n) (y n) (l n)
    · rintro _ _ _ ⟨X, x, rfl⟩ w w' k k'
      obtain ⟨Y, y, l, rfl⟩ := exists_above Λ f.sup x k w; obtain ⟨Z, z, l', rfl⟩ := exists_above Λ f.sup y k' w'
      exact le_of_tendsto_of_tendsto' ((limT x y l).add (limT y z l')) (limT x z (l.trans l')) fun n => f.add (x n) (y n) (z n) (l n) (l' n)
    intro r X X' R m few mp mono mono' x x' o o' reg reg' rel
    have chain {X : ℕ → K.Sub Unit} (mono : Monotone X) (x : ∀ l, ∃ Y : ℕ → _, (∀ n, W (Y n)) ∧ Λ.lim Y = X l) : Q.lim.Over m (X 0) (X r) →
        ∃ Y : ℕ → ℕ → _, (∀ n l, W (Y n l)) ∧ (∀ n, Monotone (Y n)) ∧ (fun l => Λ.lim (Y · l)) = X ∧ ∀ m' > m, ∀ᶠ n in 𝒰, M.Over m' (Y n 0) (Y n r) := by
      rintro ⟨_, _, z, z', hi, lo, s⟩
      choose Y y q using x
      obtain ⟨Z, u, rfl⟩ := exists_off_terms Λ cS z; obtain ⟨Z', u', rfl⟩ := exists_off_terms Λ cS z'
      let F n l := (if l ≤ r then Y l n ⊓ Y r n ⊓ Z' n else Y l n) ⊔ Y r n ⊓ Z' n ⊓ Z n
      have w n l : W (F n l) := f.sup (by split; exacts [f.inf (f.inf (y ..) (y ..)) (f.value (u' n)), y ..]) (f.inf (f.inf (y ..) (f.value (u' n))) (f.value (u n)))
      have lim l : Λ.lim (F · l) = X l := by
        have := lo.trans (mono l.zero_le)
        by_cases c : l ≤ r; exacts [by simpa [F, c, q, hi, mono c, (mono c).trans hi], by simpa [F, c, q, hi]]
      refine ⟨fun n => partialSups (F n), fun n l => Finset.sup'_induction Finset.nonempty_Iic _ (fun _ a _ => f.sup a) fun _ _ => w .., fun _ => OrderHom.mono _, funext fun l => ?_,
        fun m' lt => ((Λ.tendsto_excess₂ Z' Z).eventually_le_const (s.trans_lt lt)).mono fun n s => ?_⟩
      · induction l with
        | zero => simpa using lim 0
        | succ l ih => simpa [partialSups_add_one, ih, lim] using mono l.le_succ
      have : partialSups (F n) r ≤ Y r n ⊓ Z' n := partialSups_le _ _ _ fun l c => sup_le (by simp only [c, ↓reduceIte, inf_assoc, inf_le_right]) inf_le_left
      exact ⟨_, _, u n, u' n, this.trans inf_le_right, (inf_le_inf_right _ this).trans (le_sup_right.trans (le_partialSups (F n) 0)), s⟩
    obtain ⟨Y, y, up, rfl, big⟩ := chain mono x o; obtain ⟨Y', y', up', rfl, big'⟩ := chain mono' x' o'
    refine ge_of_tendsto (x := 𝓝[>] m) (f := (T _ _ + α * ·)) ((Continuous.tendsto (by fun_prop) m).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun m' (lt : m < m') => ?_)
    have less : η / 2 * m < η * m' := by nlinarith
    have late (Y : ℕ → ℕ → _) (reg : _ ≤ η / 2 * m) :=
      (tendsto_finsetSum (.range r) fun l _ => tendsto_irregularity Λ (graph fun _ => d) (Y · l) (Y · (l + 1))).eventually_le_const (lt_of_le_of_lt reg less)
    refine le_of_tendsto_of_tendsto (limT (y' · 0) (y' · r) (up' · r.zero_le)) ((limT (y · 0) (y · r) (up · r.zero_le)).add_const _) ?_
    filter_upwards [tendsto_one_div_add_one_ultrafilter.eventually_lt_const (mp.trans lt), big m' lt, big' m' lt, late Y reg, late Y' reg', rel.eventually Λ (fun x => graph (a · x)) up up' less]
      with n h₁ h₂ h₃ h₄ h₅ ⟨_, h₆⟩ using (firm n).robust few h₁ (up n) (up' n) (y n) (y' n) h₂ h₃ h₄ h₅ h₆
  have out {Z} := exists_off_terms Λ (ι := Unit) (Z := Z) (cS.union cU)
  obtain ⟨_, _, _, y, tight, ⟨le, S, sub, oY, o, o'⟩, z, z', lt, low, g, fix, high⟩ := H γ gp (embLim fun _ => hard) i (closed_uprod fun _ => closed) acts' swaps' Q.lim (b := B) (P := Λ.lim fun _ => P)
    (KroneckerSequence.mem_ring.2 ⟨_, fun _ => md, rfl⟩) (lies_ultralimitOperator fun _ => ld) (by rw [← map_mul, ← ultralimitOperator.map_zero]; exact congrArg _ (funext fun _ => zd))
    (by simpa using le_of_tendsto' (growth fun _ => ⊤) fun _ => top) (fun Y y => by
      obtain ⟨X, x, rfl⟩ := terms (i := .id _) y
      have h n := pure (X n) (Kron.isWild_emb (i := .id _) |>.2 (Kron.isWild_emb.1 (x n)))
      rw [← irregularity_map i.toEmb, e, show i ⊥ = Λ.lim fun _ => j ⊥ by simp]
      exact ⟨ge_of_tendsto' (growth _) (h · |>.1), le_of_tendsto_of_tendsto' (tendsto_irregularity Λ (graph _) ..) (((growth _).add_const γ).const_mul C)
        fun n => (irregularity_map j.toEmb ..).trans_le (h n).2⟩)
    firm' cU dU ⟨_, fun _ => wP, rfl⟩ (on_terms Λ fun _ => oP) (fun x m => by
      obtain ⟨x, h, q⟩ := KroneckerSequence.exists_ring_off m cU (dU.mono_left Set.subset_union_left)
      rw [← q, Keeps, img_ultra Λ (graph _)]; exact excess_eq_zero₂.1 (tendsto_nhds_unique (Λ.tendsto_excess₂ ..) (tendsto_const_nhds.congr fun n => (excess_eq_zero₂.2 (keeps _ (h n))).symm)))
    ⟨⟨G, fun z z' k => by
      obtain ⟨X, x, rfl⟩ := out z; obtain ⟨Y, y, l, rfl⟩ := exists_above Λ (W := (On _ ·)) join x k (out z')
      exact le_of_tendsto_of_tendsto' (limB x y l).abs (((Λ.tendsto_rk Y).sub (Λ.tendsto_rk X)).const_mul G) fun n => size (x n) (y n) (l n)⟩, fun u v w k k' => by
      obtain ⟨X, x, rfl⟩ := out u; obtain ⟨Y, y, l, rfl⟩ := exists_above Λ (W := (On _ ·)) join x k (out v); obtain ⟨Z, z, l', rfl⟩ := exists_above Λ (W := (On _ ·)) join y k' (out w)
      exact le_of_tendsto_of_tendsto' (limB x z (l.trans l')) ((limB x y l).add (limB y z l')) fun n => gain.le_add (x n) (y n) (z n) (l n) (l' n)⟩
    (fun _ _ z z' k => by
      obtain ⟨X, x, rfl⟩ := out z; obtain ⟨Y, y, l, rfl⟩ := exists_above Λ (W := (On _ ·)) join x k (out z')
      exact le_of_tendsto' (limB x y l) fun n => neg _ _ (x n) (y n) (l n)) c0 (by
      have x := tendsto_const_nhds_iff.1 (limT (X := fun _ => ⊥) (fun _ => f.value (by in_class)) (fun _ => wP) bot_le)
      have y := tendsto_const_nhds_iff.1 (limB (X := fun _ => ⊥) (Y := fun _ => ⊤) (fun _ => by in_class) (fun _ => by in_class) bot_le)
      simpa [tendsto_const_nhds_iff.1 (growth fun _ => P), x, y] using bad)
  obtain ⟨Y, wild, rfl⟩ := terms y
  obtain ⟨A, inside, cA, oY⟩ := On.exists_countable oY
  have far {Z : K.Sub Unit} (z : On (M.sites ∪ M.spare ∪ U)ᶜ Z) (o : On Sᶜ Z) :=
    exists_off_terms Λ ((cS.union cU).union cA) (On.mono (On.inter z o) fun _ h m => m.elim h.1 (h.2 <| inside ·))
  obtain ⟨Z, u, rfl⟩ := far z o; obtain ⟨Z', u', l, rfl⟩ := exists_above Λ (W := (On _ ·)) join u le (far z' o')
  choose V away cV oV using fun p : ℕ × Bool => On.exists_countable (show On _ (cond p.2 (Z p.1) (Z' p.1)) from p.2.rec (u' _) (u _))
  choose O cO oO using fun n => Sited.exists_fixed (Y n)
  obtain ⟨h, stay, apart⟩ := Summit.Prime.exists_away ((cS.union cU).union cA) (Set.countable_iUnion cV) (Set.countable_iUnion cO)
    (Set.subset_compl_iff_disjoint_left.1 (Set.iUnion_subset away))
  rw [← On.fixed oY fun s m => stay s (.inr m), e, copy] at tight low
  simp only [← j.map_perm] at tight low
  replace wild n : M.IsWild j (j (perm h (Y n))) := j.map_perm h (Y n) ▸ (wild n).moved fun s m => stay s (.inl (.inl m))
  have r {Z : N.Sub Unit} (o : On (M.sites ∪ M.spare ∪ U ∪ A)ᶜ Z) := On.mono o (Set.compl_subset_compl.2 Set.subset_union_left)
  have w n {Z} o := f.inf (f.rational (wild n)) (f.value (On.mono (@r Z o) (Set.compl_subset_compl.2 Set.subset_union_left)))
  have gap := (Λ.tendsto_rk Z').sub (Λ.tendsto_rk Z)
  obtain ⟨n, h₁, h₂, h₃, h₄⟩ := (((growth _).eventually_le_const (tight.trans_lt (lt_two_mul_self gp.1))).and <| ((Λ.tendsto_rk Z).eventually_lt (Λ.tendsto_rk Z') lt).and <|
    ((((((growth fun n => j (perm h (Y n))).add_const c).sub_const α).mul gap).add (limT (fun n => w n (u n)) (fun n => w n (u' n)) fun n => inf_le_inf_left _ (l n))).eventually_lt_const (by simpa using low)).and <|
    (gap.const_mul (-(4 * γ))).eventually_lt (limB (fun n => on_moved fix (r (u n))) (fun n => on_moved fix (r (u' n))) fun n => (perm g).mono (l n))
      (by rw [← copy, ← copy]; linarith [mul_pos gp.1 (sub_pos.2 lt)])).exists
  have v s : On (⋃ p, V p)ᶜᶜ (cond s (Z n) (Z' n)) := On.mono (oV (n, s)) (by rw [compl_compl]; exact Set.subset_iUnion ..)
  refine ⟨perm h (Y n), Z n, Z' n, wild n, h₁, ⟨l n, (⋃ p, V p)ᶜ, fun _ m k => Set.iUnion_subset away k (.inl (.inl m)), j.on ?_, v true, v false⟩, r (u n), r (u' n), h₂, h₃, g, fix, h₄.le⟩
  exact On.mono (On.image ⟨_, Set.subset_iUnion O n, cO n, oO n⟩ h) apart.subset_compl_left

end FormsAsCovers.Labels
