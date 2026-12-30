import Gln.GaussianModel.Ramanujan.HardFields.FlagOnRegisters
import Gln.GaussianModel.Ramanujan.HardFields.Conditioning
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Lists.Gradings
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Lists.AbsorbingBits

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations Maass.HardSubspace₂.Scales Filter Topology Real
open Maass.HardSubspace₂ (Bits)
open Maass.HardSubspace₂.SeparatingFlags₂ (Tests)
open Maass.HardSubspace₂.SeparatingFlags₂.Flags (Regular unit)
open Maass.HardSubspace₂.SeparatingFlags₂.Lists (single)
open Maass.HardSubspace₂.Condition (Semistable)

abbrev Gate := Σ n, Mat (Bits n) (Bits n)

variable {L : Lin} [Ranked L] {p M N n : ℕ} {s : ℕ → Gate}

def Gate.on (g : Gate) (M : ℕ) : Mat (Bits M) (Bits M) := if h : g.1 ≤ M then onPos (Fin.castLEEmb h) g.2 else 1

@[simp] theorem Gate.on_self (g) : Gate.on ⟨n, g⟩ n = g := (dite_eq_left le_rfl).trans <| Mat.ext fun v z => by
  have (u : Bits n) : Function.extend (Fin.castLEEmb le_rfl) u z = u := extend_eq (fun _ => rfl) (by simp)
  simp only [onPos_app, this]; rfl

def Follows (s : ℕ → Gate) (y : SubspaceFlag₂ L (Bits M)) : Prop := ∀ j, Lowers y ((s j).on M) ((j + 1) * log 2)

structure Full (s : ℕ → Gate) : Prop where
  units (n q) : ∃ j, s j = ⟨n, single q⟩
  bit (a b) : ∃ j : ℕ, (j + 1 : ℝ) ≤ 40 ∧ s j = ⟨1, unit a b⟩
  half (i : ℕ) : ∃ j : ℕ, (j + 1 : ℝ) ≤ (i + 1) * 40 ∧ s j = ⟨2 ^ (i + 1), .pull (· ∘ blockSwap (2 ^ i) (2 ^ i))⟩

theorem Full.regular (h : Full s) {y : SubspaceFlag₂ L (Bits (2 ^ N))} (f : Follows s y) : Regular y 40 := by
  refine ⟨by simp, fun a b => ?_, fun i l => ?_⟩
  · obtain ⟨j, o, e⟩ := h.bit a b
    convert (f j).mono (m := 40) (by grw [o, log_two_lt_d9]; norm_num)
    rw [e, Gate.on, dite_eq_left N.one_le_two_pow]; refine Mat.ext fun v z => ?_
    simp only [onPos_app, unit, Mat.of_app]; congr 2
    exact (extend_eq (Fin.forall_fin_one.2 (by exact Function.update_self 0 b z)) fun q n => Function.update_of_ne (fun e => n ⟨0, e.symm⟩) ..).symm
  obtain ⟨j, o, e⟩ := h.half i
  replace l : 2 ^ (i + 1) ≤ 2 ^ N := Nat.pow_le_pow_right two_pos ((Nat.pow_lt_pow_iff_right one_lt_two).1 l)
  convert (f j).mono (m := 40 * log (2 * 2 ^ i)) (by grw [o, ← pow_succ', log_pow]; push_cast; linarith)
  rw [e, Gate.on, dite_eq_left l]
  refine (onPos_pull _ (fun a => Fin.ext ?_) fun q n => Fin.ext ?_).symm
  · simp only [Fin.coe_castLEEmb, Fin.val_castLE, blockSwap_val, swapNat]; split_ifs <;> omega
  · have : ¬q.1 < 2 ^ (i + 1) := fun h => n ⟨⟨q, h⟩, rfl⟩
    simp only [blockSwap_val, swapNat]; split_ifs <;> omega

theorem Full.exists_long (h : Full s) (H : Witnesses p) : ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∃ (L : Lin) (_ : World L) (_ : HasChar L p) (y : SubspaceFlag₂ L (Bits (2 ^ N))),
    (Neutral : Class L).HasSwaps ∧ (∀ t, Neutral (y t)) ∧ Bounded y ∧ Follows s y ∧ c * √2 ^ N ≤ exchangeDisplacement y .univ := by
  obtain ⟨c, pos, H⟩ := exists_first H
  have q : 0 < log 2 / 3 := by positivity
  refine ⟨log 2 / 3 * (√c / 10), by positivity, ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually H).mono fun N H => ?_⟩
  obtain ⟨B, k⟩ := exists_nearly (T := alphabet fun j => (s j).on (2 ^ N)) (fun a b => let ⟨j, e⟩ := h.units _ (a, b)
    ⟨j + 3, .of ⟨j, by simp only [e, Gate.on_self]; congr 1; ext; simp only [entries, single, Mat.of, Matrix.single, Matrix.of_apply]; aesop⟩⟩) (by positivity) (H _)
  obtain ⟨_, _, _, ⟨C⟩⟩ := exists_registers k
  obtain ⟨L, _, _, y, swaps, n, b, obeys, far⟩ := C.exists_flag_far_from_transpose p
  refine ⟨L, _, ‹_›, (log 2 / 3) • y, swaps, fun t => Flag.smul_apply y q t ▸ n _, b.smul q, fun j => ?_, ?_⟩
  · exact Maass.HardSubspace₂.SeparatingFlags₂.Lists.lowers_smul (l := (j + 3 : ℕ)) (fun t v m => by
      simpa only [← Maass.HardSubspace₂.Copies.ofMatrix_app, ofMatrix_entries] using obeys _ ⟨j, rfl⟩ t v m) q (by push_cast; nlinarith [j.cast_nonneg (α := ℝ)])
  rw [Maass.HardSubspace₂.SeparatingFlags₂.Lists.disp_smul_of_nonneg _ q.le, ← whole_eq_disp_univ, mul_assoc]; gcongr
  exact le_of_sq_le_sq (far.trans_eq' (by rw [mul_pow, sq_root, div_pow, sq_sqrt pos.le]; push_cast; ring)) (measureRootMeanSquare_nonneg _)

abbrev repeatedGateTests (s : ℕ → Gate) (i J : ℕ) : Tests := ⟨2 ^ i, J, i.two_pow_pos, fun t => (s (Nat.log 2 (t + 1))).on _⟩

theorem Full.exists_views (h : Full s) (H : Witnesses p) : ∃ c > (0 : ℝ), ∃ (b : ℕ → ℝ) (i₀ : ℕ), ∀ N : ℕ, ∃ F : Fld p, ∀ i ≥ i₀, i ≤ N →
    ∃ z : SubspaceFlag₂ F.L (Bits (2 ^ i)), (repeatedGateTests s i N).Fits c (b i) (1 / (N + 1)) z := by
  obtain ⟨c, pos, H⟩ := h.exists_long H
  obtain ⟨i₀, big⟩ := eventually_atTop.1 (eventually_le_root 1200 (half_pos pos))
  choose place e using h.units
  choose w hw using fun n => Finite.exists_le fun q => (place n q + 1) * log 2
  refine ⟨c / 2 / 2, by positivity, fun i => 2 * w (2 ^ i) + 1, i₀, fun J => ?_⟩
  obtain ⟨N, ⟨L, _, _, y, swaps, n, b, f, far⟩, large⟩ := (H.and (eventually_ge_atTop J)).exists
  have : Maass.IsRich L := ⟨.of_hasSwaps (Integers.hasPackings le_rfl) swaps le_top⟩
  refine ⟨.of L, fun i lo hi => ?_⟩
  have l := Nat.pow_le_pow_right two_pos (hi.trans large)
  have down := ((h.regular f).doublingTower_block_of_le le_rfl).tower.le (hi.trans large)
  rw [show block 0 (2 ^ N) = (.univ : Set (Fin (2 ^ N))) by ext; simp] at down
  replace down := (le_div_iff₀ (by positivity)).1 (((le_div_iff₀ (by positivity)).2 (far.trans (le_add_of_nonneg_right (by positivity)))).trans down)
  let E := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' l))
  obtain ⟨z, n, b, size, low⟩ := Maass.HardSubspace₂.SeparatingFlags₂.Lists.exists_absorb E n b
  rw [show Set.range (E ∘ .inl) = block 0 (2 ^ i) from (Fin.range_castLE l).trans (by ext; simp)] at size
  replace f : Follows s z := fun j => by
    by_cases o : (s j).1 ≤ 2 ^ i; swap
    · rw [Gate.on, dite_eq_right o]; exact fun t v m => by simpa using z.antitone (sub_le_self _ (by positivity)) m
    refine low _ _ (show Lowers y _ _ from ?_); convert f j using 1
    refine Eq.trans (b := onPos (Fin.castLEEmb l) ((s j).on (2 ^ i))) (Mat.ext fun v x => ?_) (by simp only [Gate.on, o, o.trans l, dite_true, onPos_onPos]; rfl)
    simp only [onPos_app, Maass.HardSubspace₂.SeparatingFlags₂.Lists.select, Mat.of_app]; congr! 3 with u
    exact (extend_eq (e := Function.Embedding.inl.trans E.toEmbedding) (by simp) (E.surjective.forall.2 (by simp))).symm
  refine Exists.imp (fun _ => And.right) <| Maass.HardSubspace₂.SeparatingFlags₂.Lists.exists_fits swaps (repeatedGateTests s i J) n b (half_pos pos).le ?_ (fun t => (f _).mono ?_)
    (fun q => by simpa only [e, Gate.on_self] using! (f _).mono (hw _ q)) (Nat.one_div_pos_of_nat (n := J))
  · rw [size, show √(2 ^ i : ℕ) = √2 ^ i from (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 (by simp [sq_root])]
    linarith [big i lo, i.cast_nonneg (α := ℝ)]
  · rw [← Nat.cast_add_one, ← log_pow, pow_succ']; gcongr; exact mod_cast Nat.pow_log_le_self 2 t.1.succ_ne_zero

theorem Full.exists_field (h : Full s) (H : Witnesses p) : ∃ F : Fld p, ∃ c > (0 : ℝ), ∀ᶠ i : ℕ in atTop, ∃ z : SubspaceFlag₂ F.L (Bits (2 ^ i)),
    Bounded z ∧ Semistable z ∧ c * √2 ^ i ≤ exchangeDisplacement z .univ ∧ Follows s z := by
  obtain ⟨c, pos, b, i₀, H⟩ := h.exists_views H
  choose F H using H
  refine ⟨.uprod (hyperfilter ℕ) F, c, pos, (eventually_ge_atTop i₀).mono fun i lo => ?_⟩
  choose! y H using fun N => H N i lo
  have late (n : ℕ) : ∀ᶠ N in hyperfilter ℕ, n ≤ N := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  replace H := (late i).mono H
  have e := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have bd : ∀ᶠ N in hyperfilter ℕ, y N (-(b i + 1)) = ⊤ ∧ y N (b i + 1) = ⊥ := H.mono fun N h =>
    have k := Flag.lawSupportedIn_Icc_iff.1 h.lawSupportedInIcc₂; ⟨top_unique (k.1.ge.trans ((y N).antitone (by simp))), k.2 _ (by simp)⟩
  have U := Maass.HardSubspace₂.unifSq_of_bounded bd
  have Λ : UltraOn (hyperfilter ℕ) (.supported fun N => (F N).L) (Fld.uprod (hyperfilter ℕ) F).L := Maass.FieldUltraproduct.ultra _ _
  obtain ⟨z, f⟩ := Maass.HardSubspace₂.exists_flagTo Λ (fun _ => Families.supported_of_countable) U
  have le (Y) : z.meanOn (Lin.Sub.pow _ Y) ≤ 0 := by
    obtain ⟨Y, p, rfl⟩ := Λ.surjective Y
    rw [← Λ.lim_pow p]; exact le_of_tendsto_of_tendsto (f.meanOn U Families.supported_of_countable) e (H.mono fun _ h => h.semistable _)
  have st : Semistable z := .of_unit (le_antisymm (by simpa using le ⊤)
    (neg_zero.ge.trans (le_of_tendsto_of_tendsto e.neg (Flag.Lim.Tends.mean f U) (H.mono fun _ h => h.mean)))) le
  refine ⟨z, ⟨b i + 1 + 1, top_unique ?_, bot_unique ?_⟩, st, ?_, fun j => f.le_comap f tendsto_const_nhds ?_⟩
  · exact (Λ.lim_top.ge.trans (Λ.lim_mono (Families.top _) (f.mem _) (bd.mono fun _ b => b.1.ge))).trans (f.near (by linarith)).2
  · exact (f.near (by simp)).1.trans ((Λ.lim_mono (f.mem _) (Families.bot _) (bd.mono fun _ b => b.2.le)).trans Λ.lim_bot.le)
  · have := (ge_of_tendsto (b := c ^ 2 * (2 ^ i : ℕ) * 2 ^ 2 ^ i) ((Flag.Lim.Tends.norm f U).pow 2) (H.mono fun _ h => h.norm)).trans (Maass.HardSubspace₂.SeparatingFlags₂.Flags.norm_le_whole st)
    exact le_of_sq_le_sq (by rw [mul_pow, sq_root, ← whole_eq_disp_univ]; simpa using this) (measureRootMeanSquare_nonneg _)
  filter_upwards [H, late (2 ^ j)] with N h l
  obtain ⟨t, e⟩ := Nat.exists_eq_add_one.2 j.two_pow_pos
  have := h.lowers ⟨t, by dsimp only; omega⟩
  simp only [← Nat.cast_add_one, ← e, Nat.log_pow one_lt_two] at this
  rwa [Nat.cast_pow, Nat.cast_two, ← pow_succ', log_pow, Nat.cast_add_one] at this

end RamanujanBound.HardFields
