import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.WidthBound
import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.IndependentPoints
import Gln.GaussianModel.RankTwo.BaseChange.Values.Main
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section
namespace RankTwoForms.Algebraicity₂.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored Displacement HardSubspace₂ Lin.Sub Finset Surf Filter Topology
open Function (update)
open scoped BigOperators

section
variable {k : Lin} [Tensor k] {m R : ℕ}

theorem exists_charts [Complete k] [IsRich k] (u : (Laurent.Op (Fun k))ˣ) : ∃ v : ℕ → Graph k, (∀ n, IsChart (v n)) ∧ ulim _ v = u.1.graph := by
  obtain ⟨X, -, e⟩ := exists_ultralimit_eq u.1.graph
  choose θ _ b d using fun n => (rich_top (Ω := k)).exists_bijective_near (R := X n) trivial
  refine ⟨fun n => (θ n).graph, fun n => IsChart.iff.2 ⟨by simp, fun x r => (b n).1 (by simpa using r)⟩, e ▸ ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) d ?_)⟩
  have t := tendsto_rk_ultralimit (K := fun _ => k) (ι := Unit) (hyperfilter ℕ)
  convert (((t fun n => (X n).comap .inl).add (t fun n => (X n).comap .inr)).const_mul 2).add ((tendsto_rk_ultralimit _ X).const_sub (Nat.card Unit : ℝ)) using 2
  simp [e, (isChart_graph u).injective]

theorem thick {s} (h : s ∈ Fun.tuples m) : Thick (hyperfilter ℕ) (· ∈ s) := by
  intro A a
  refine (Eventually.and (f := Fun.tuples m) (p := (· ∈ s)) h ?_).exists
  clear h s
  induction m with
  | zero => simp
  | succ m h =>
    refine eventually_bind.2 (h.mono fun z h => eventually_map.2 (Eventually.mono (p := (· ∈ A)) a fun n m i => ?_))
    cases i using Fin.lastCases <;> simp [m, h]

theorem eventually_le {𝒱 : Ultrafilter (Fin R → ℕ)} {w : (Fin R → ℕ) → ℝ} {B ε : ℝ} {s : Set (Fin m → ℕ)} {i} (p : 0 < m) (t : s ∈ Fun.tuples m)
    (box : ∀ A ∈ 𝒱, ∃ L : Fin R → Fin m → ℕ, (∀ i, L i ∈ s) ∧ ∀ c : Fin R → Fin m, (fun i => L i (c i)) ∈ A)
    (h : ∀ n, (∀ᶠ a in hyperfilter ℕ, w (update n i a) ≤ B) ∧ ∀ z ∈ s, ∀ z' ∈ s, ∑ a, w (update n i (z a)) ≤ ∑ a, (w (update n i (z' a)) + ε)) :
    ∀ᶠ n in 𝒱, w n ≤ B + ε := by
  refine (𝒱.em _).resolve_right fun a => ?_
  obtain ⟨L, l, a⟩ := box _ a
  have : NeZero m := ⟨p.ne'⟩
  obtain ⟨b, h⟩ := h (L · 0)
  obtain ⟨z, m, b⟩ := thick t _ b
  obtain ⟨j, -, h⟩ := exists_le_of_sum_le univ_nonempty (h _ (l i) z m)
  refine a (update 0 i j) ?_
  simp only [Function.apply_update L]
  exact h.trans (add_le_add (b j) le_rfl)

theorem tendsto_width {J : Type} [Fintype J] (W : Maass.Partition k J) (X : ℕ → k.Sub Unit) :
    Tendsto (fun n => width W (X n)) (hyperfilter ℕ) (𝓝 (width (W.image (Fun.const k).toEmb) (ulim _ X))) :=
  (tendsto_rk_ultralimit _ X).sub (tendsto_finsetSum _ fun j _ => by simpa using tendsto_rk_ultralimit (hyperfilter ℕ) fun n => X n ⊓ W j)

end

variable {K F : Ground} {e : K.Hom F} {Q : Residue e} {P : F.S.Prim} {A C : ℕ} {c η σ : ℝ} {β J : Type} [Fintype J] {R T U : Set Site}

theorem eventually_width {L : Labels Q P C η β} (t : Moved L T) (b : Blinding Q P c R) (pos : 0 < η) (small : η ≤ c / 2) (s0 : 0 < σ) (d : Disjoint T R)
    (dT : Disjoint T U) (dR : Disjoint R U) {W : Maass.Partition K.k J} (w : W.In (On U)) {B B' Y} {y : J → β → Bool} {φ : J → ℕ → Graph Q.N.k} {S : J → Set Site}
    (bt : Between (W.image Q.base.emb.toEmb) (On U) σ B B' Y) (oY : On U Y) (copy : ∀ j, ∃ g, ulim _ (φ j) = perm g (L.φ (y j)).1.graph) (oφ : ∀ j n, On (S j) (φ j n))
    (sub : ∀ j, S j ⊆ U) (off : ∀ j, W.In (On (S j)ᶜ)) (idle : ∀ j, On (S j)ᶜ (B j) ∧ On (S j)ᶜ (B' j)) (p : β) : ∀ᶠ n in hyperfilter ℕ,
      width ((W.image (b.far.comp e).emb.toEmb).map (y · p)) (b.δ (turn ((W.image Q.base.emb.toEmb).mix (φ · n)) Y)) ≤
        (24 / ((c / 2 / (C + 1)) ^ 2 / 2) + 15) * (η * σ) := by
  have const {K : Ground} (X : K.k.Sub Unit) : K.S.V.const (Fun.const _ X) := K.S.const_eq ▸ ⟨X, trivial, rfl⟩
  have eW {N : Ground} (f : K.Hom N) : (W.image f.emb.toEmb).image (Fun.const _).toEmb = (W.image (Fun.const _).toEmb).image (Fun.map f.emb).toEmb :=
    Maass.Partition.ext fun _ => by simp
  have o j : On (S j) (ulim (hyperfilter ℕ) (φ j)) := on_ultralimit (.of_forall (oφ j))
  have := width_le t b pos small d (W := W.image (Fun.const _).toEmb) (fun _ => const _) ((w.subset dT.subset_compl_left).emb _) ((w.subset dR.subset_compl_left).emb _)
    (eW Q.base ▸ bt.map (P' := Q.N.S.V.const.toClass ⊓ On Tᶜ) (Fun.const _).toEmb fun X x => ⟨const X, On.compl (SitedFieldEmbedding.on _ x) dT⟩)
    (fun j => On.compl (SitedFieldEmbedding.on _ (bt.high_mem j)) dR) (const Y)
    (On.compl (SitedFieldEmbedding.on _ oY) dT) copy (fun j => On.compl (On.mono (o j) (sub j)) dT) (fun j => (((off j).emb _).emb _).off_compl (o j))
    (fun j => ⟨On.indep_compl (o j) (SitedFieldEmbedding.on _ (idle j).1), On.indep_compl (o j) (SitedFieldEmbedding.on _ (idle j).2)⟩)
    (fun n => On.compl (turn_mem _ ((w.emb Q.base.emb).mix fun j => On.mono (oφ j n) (sub j)) oY) dR) (by simp [Partition.mix]) p
  refine (tendsto_width ..).eventually_le_const (lt_of_le_of_lt (le_of_eq_of_le ?_ this) (by linarith [mul_pos pos s0]))
  congr 1
  exact Maass.Partition.ext fun _ => by simp [Partition.map_apply, Partition.image]

theorem inv_le (𝓗 : HardSubspace K.k A) (large : 2 ≤ A) (L : Labels Q P C η (Fin 𝓗.b × Fin 𝓗.b)) (pos : 0 < η) (small : η ≤ c / 2)
    (blind : ∀ R : Set Site, R.Countable → R.Infinite → Nonempty (Blinding Q P c R))
    (close : ∀ v : Fin 𝓗.R → ℕ → Graph Q.N.k, (∀ j, ulim _ (v j) = (L.φ (𝓗.y j)).1.graph) →
      ∃ ε ≤ (1 / 𝓗.L : ℝ), ∃ s ∈ Fun.tuples 𝓗.m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables (.id _) ε (v · ∘ z) (v · ∘ z')) :
    1 / 𝓗.L ≤ 𝓗.b ^ 2 * ((24 / ((c / 2 / (C + 1)) ^ 2 / 2) + 18) * η) := by
  choose v chart lim using fun j => exists_charts (L.φ (𝓗.y j))
  obtain ⟨S, -, cS, ov⟩ := On.exists_countable_family fun a : _ × ℕ => on_univ (v a.1 a.2)
  obtain ⟨g, copies, off⟩ := exists_copies (Fin 𝓗.R) Set.countable_empty cS 𝓗.countable (by simp)
  have cU := 𝓗.countable.union (Set.countable_iUnion fun j => cS.image (g j))
  have sub j : g j '' S ⊆ 𝓗.S₀ ∪ ⋃ j, g j '' S := fun s m => .inr (Set.mem_iUnion_of_mem j m)
  obtain ⟨T, cT, dT, ⟨t⟩⟩ := exists_moved L cU
  obtain ⟨R, dR, cR, iR⟩ := Set.Infinite.exists_subset_countable_infinite (s := ((𝓗.S₀ ∪ ⋃ j, g j '' S) ∪ T)ᶜ) fun f =>
    Set.not_countable_univ (Set.union_compl_self _ ▸ (cU.union cT).union f.countable)
  obtain ⟨dR, d⟩ := Set.disjoint_union_right.1 (Set.subset_compl_iff_disjoint_right.1 dR)
  obtain ⟨b⟩ := blind R cR iR
  obtain ⟨𝒱, box⟩ := exists_tuples (hyperfilter ℕ) 𝓗.R
  let φ j n := perm (g j) (v j n)
  have hφ j n : IsChart (φ j n) ∧ On (g j '' S) (φ j n) := ⟨(chart j n).map _, On.image (ov (j, n)) _⟩
  have copy j : ulim _ (φ j) = perm (g j) (L.φ (𝓗.y j)).1.graph := by simp [φ, ← lim]
  let Y (n : Fin 𝓗.R → ℕ) := turn (total (𝓗.Q.image Q.base.emb.toEmb) fun i j => φ j (n i)) (Q.base.emb 𝓗.U)
  have narrow i p : ∀ᶠ n in 𝒱, width ((𝓗.Q.image (b.far.comp e).emb.toEmb).map fun π => 𝓗.y (π i) p) (b.δ (Y n)) ≤
      (24 / ((c / 2 / (C + 1)) ^ 2 / 2) + 15) * (η * 𝓗.σ) + 3 * (η * 𝓗.σ) := by
    let W := 𝓗.Q.map (· i)
    have w : W.In (On (𝓗.S₀ ∪ ⋃ j, g j '' S)) := (𝓗.Q_on.subset Set.subset_union_left).map _
    have eW : (𝓗.Q.image Q.base.emb.toEmb).map (· i) = W.image Q.base.emb.toEmb := Maass.Partition.ext fun _ => by simp [W, Partition.map_apply, Partition.image]
    have eW' : ((𝓗.Q.image (b.far.comp e).emb.toEmb).map fun π => 𝓗.y (π i) p) = (W.image (b.far.comp e).emb.toEmb).map (𝓗.y · p) :=
      Maass.Partition.ext fun _ => eq_of_forall_ge_iff fun _ => by simp [W, Partition.map_apply]; grind
    let Φ n := (W.image Q.base.emb.toEmb).mix (φ · n)
    have field : Q.N.S.V.field (ulim _ Φ) := by
      simp only [Φ, Partition.mix, ultralimit_finsetSup, ultralimit_inf, ulim_const_eq_ultrapowerDiagonal, copy]
      exact Class.finsetSup _ fun j _ => Class.inf _ (SubField.perm_mem _ _ (L.subsheaf _).1) (Q.N.S.V.le (Q.N.S.const_eq ▸ ⟨_, trivial, rfl⟩))
    obtain ⟨m, p0, s, hs, close⟩ := ((eventually_gt_atTop 0).and
      (K.S.eventually_close (f := Q.base.emb) (y := fun _ : Unit => Φ) (fun _ => Q.base.change.field_eq ▸ field) (mul_pos pos 𝓗.σ_pos))).exists
    refine eventually_le (i := i) p0 hs (box _ _ fun _ => thick hs) fun n => ?_
    obtain ⟨B, B', X, bt, oX, idle, h⟩ := exists_position (𝓗.map Q.base.emb) off copies.pairwise (θ := fun i j => φ j (n i)) (fun _ _ => hφ ..) i
    have h a : Y (update n i a) = turn (Φ a) X := by
      refine Eq.trans ?_ ((h (φ · a) fun _ => hφ ..).trans (congrArg (fun W : Maass.Partition _ (Fin 𝓗.R) => turn (W.mix (φ · a)) X) eW))
      exact congrArg (turn · _) (congrArg _ (Function.comp_update (fun a j => φ j a) n i a))
    simp only [h, eW']
    refine ⟨eventually_width t b pos small 𝓗.σ_pos d.symm dT.symm dR w (eW ▸ bt) oX (fun j => ⟨_, copy j⟩) (fun _ _ => (hφ ..).2) sub
      (fun j => (𝓗.Q_on.subset (off j).subset_compl_right).map _) idle p, fun z m z' m' => ?_⟩
    have o n : On Rᶜ (Φ n) := On.compl ((w.emb _).mix fun j => On.mono (hφ j n).2 (sub j)) dR
    have test z m z' m' := Degenerates.sum_le (δ := b.δ) (f' := (b.far.comp e).emb) ⟨b.on, b.base⟩ (close z m z' m') cR (fun _ => o _) (fun _ => o _) (On.compl oX dR)
    generalize (W.image (b.far.comp e).emb.toEmb).map (𝓗.y · p) = V
    have := add_le_add (test z m z' m' ⊤) (add_le_add (test z' m' z m (V true)) (test z' m' z m (V false)))
    simp only [width, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib, inf_top_eq, Function.comp, sum_const, nsmul_eq_mul] at this ⊢
    linarith
  obtain ⟨ε, le, s, hs, close⟩ := close v lim
  obtain ⟨z, m⟩ := Ultrafilter.nonempty_of_mem hs
  obtain ⟨Z, mZ, narrow⟩ := box _ _ (fun _ => thick hs) _ (eventually_all.2 fun i => eventually_all.2 (narrow i))
  obtain ⟨a, still⟩ := exists_still 𝓗 Q.base.emb (X := fun i j a => v j (Z i a)) (Y := fun j a => v j (z a)) large (fun i => by
    obtain ⟨T, Θ, u, t, p, o, h⟩ := close _ (mZ i) z m S cS
    exact ⟨T, Θ, by simp [u], t, p, o, fun j => (h j).trans le⟩) (Fintype.card_fin _) cS off copies.pairwise (fun _ j _ => ⟨chart .., ov (j, _)⟩) fun j _ => ⟨chart .., ov (j, _)⟩
  have oU : On Rᶜ 𝓗.U := On.compl (On.inl 𝓗.U_on) dR
  have oY n : On Rᶜ (Y n) := turn_mem _ (On.compl (((𝓗.Q_on.subset Set.subset_union_left).emb _).mix fun _ =>
    composite_mem _ fun _ => On.mono (hφ ..).2 (sub _)) dR) (SitedFieldEmbedding.on _ oU)
  have wide := 𝓗.wide (b.far.comp e).emb (b.δ (Y fun i => Z i (a i)))
    ((congrArg _ (b.base oU)).ge.trans ((b.δ.dist_le (oY _) (Q.base.emb.on oU)).trans still))
  have := wide.trans (expect_le ⟨⟨0, 𝓗.R_pos⟩, mem_univ _⟩ fun i _ => sum_le_sum fun p _ => narrow a i p)
  refine le_of_mul_le_mul_right ?_ 𝓗.σ_pos
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at this
  convert this using 1 <;> ring

instance narrowing : Narrowing where
  out {k _ _} C c η₀ hard c0 p0 := by
    obtain ⟨C', close⟩ := Fun.exists_close (Unit ⊕ Unit)
    set D := 24 / ((c / 2 / (C + 1)) ^ 2 / 2) + 18 with eD
    have t := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_gt_atTop
    obtain ⟨r, h₁, h₂, h₃, h₄⟩ := ((t η₀⁻¹).and ((t (c / 2)⁻¹).and ((t C').and (t D)))).exists
    obtain ⟨𝓗⟩ := hard ((r + 3) * (C + 1) * 2)
    have two : (2 : ℝ) ≤ 𝓗.L := mod_cast 𝓗.two_le_b.trans 𝓗.b_le_L
    have one := one_le_two.trans two
    have bL : (𝓗.b : ℝ) ≤ 𝓗.L := mod_cast 𝓗.b_le_L
    have big := pow_le_pow_left₀ zero_le_two two r
    have big' := big.trans (pow_le_pow_right₀ one (r.le_add_right 3))
    obtain ⟨η, eη⟩ : ∃ η : ℝ, η⁻¹ = 𝓗.L ^ (r + 3) := ⟨_, inv_inv _⟩
    have pos : 0 < η := inv_pos.1 (by rw [eη]; positivity)
    have le {x : ℝ} (p : 0 < x) (h : x⁻¹ < 2 ^ r) : η ≤ x := (inv_le_inv₀ p pos).1 (by linarith)
    have lt {x : ℝ} (h : x < 2 ^ r) : 𝓗.L ^ 2 * (x * η) < 1 / 𝓗.L := calc
      _ < 𝓗.L ^ 2 * (𝓗.L ^ r * η) := by gcongr; linarith
      _ = _ := by rw [← inv_inv η, eη, pow_add]; field_simp
    refine ⟨η, ⟨pos, le p0 h₁⟩, Fin 𝓗.b × Fin 𝓗.b, inferInstance, ?_, fun {K F} f e Q P L blind => ?_⟩
    · rw [eη, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow]; exact (pow_le_pow_left₀ (by positivity) bL 2).trans (pow_le_pow_right₀ one (by omega))
    refine (inv_le (𝓗.map (f.comp (SubField.incl _))) (by nlinarith [Nat.zero_le (r * C)]) L pos (le (by positivity) h₂) blind fun v lim => ⟨C' * η, ?_, ?_⟩).not_gt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) bL 2) (by positivity)) (lt h₄))
    · obtain h | h := le_total (C' * η) 0
      exacts [h.trans (by positivity), (le_mul_of_one_le_left h (one_le_pow₀ one)).trans (lt h₃).le]
    obtain ⟨N, A, μ, h, oN, oA, lo, hi, full, cheap⟩ := L.smooth
    obtain ⟨n, -, p⟩ := Sys.over_sys.1 h
    simp only [const_eq, Sys.hull_sys, le_div_iff₀ p] at n full cheap
    obtain ⟨N, -, rfl⟩ := n
    refine close pos lo p ((SitedFieldEmbedding.on_iff _).1 oN) oA (fun j => lim j ▸ L.on_φ _) (fun j => by norm_num [lim]) full (fun j => lim j ▸ cheap _) 𝓗.m ?_
    calc
      _ ≤ (η⁻¹ ^ C / η) ^ 2 := by gcongr
      _ = (𝓗.L : ℝ) ^ ((r + 3) * (C + 1) * 2) := by rw [div_eq_mul_inv, ← pow_succ, eη, pow_mul, pow_mul]
      _ ≤ _ := (pow_le_pow_right₀ one (Nat.le_mul_of_pos_right _ (two_pos.trans_le 𝓗.two_le_b))).trans (mod_cast 𝓗.le_m)

end RankTwoForms.Algebraicity₂.Narrow
