import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Defs
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps

noncomputable section
namespace RankTwoForms.Integers.Minkowski
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Limit Maass Lin.Sub Filter Topology

variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι] {S R : Set Site}

theorem on_copy (c : Copy L' L) {Y : L'.Sub ι} (d : c.dom Y) : On S Y → On S (c Y) :=
  fun ⟨T, l, t, h⟩ => ⟨T, l, t, fun g f => (c.map_perm g d).symm.trans (congrArg _ (h g f))⟩

variable [HasCopies L]

theorem neBot_copies (Λ : Power L L') : Λ.emb.copies.NeBot := Λ.emb.neBot_copies Λ.keeps (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)

theorem exists_swap {α : Type} [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) (g : Equiv.Perm Site) (r : R.Countable)
    (f : ∀ s ∈ R, g s = s) : ∃ A, Neutral A ∧ On Rᶜ A ∧ IsPacking A ∧ ∀ a, turn A (X a) = perm g (X a) := by
  obtain ⟨s, big⟩ := exists_seq_tendsto (atTop : Filter (Finset α))
  choose A n o p d using fun n : ℕ => (GaussianFoundations.Integers.rich le_rfl).exists_swap_family (fun a : s n => exchangeable_of_constants_le le_rfl (X a)) g r f
    (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨K, _, ⟨Λ⟩⟩ := exists_power L
  obtain ⟨S, c, oX⟩ := exists_on_family X
  obtain ⟨π, B, fix, t⟩ := Λ.exists_lim_perm (X := A) (.of_ht_le (C := 0) (.of_forall fun i => ⟨(n i).1, by simp [(n i).2]⟩)) (r.union (c.union (c.image g)))
  have nB : Neutral B := Λ.strict_le ⟨_, t, fun i => (neutral_perm _).2 (n i)⟩
  have oB := Λ.on_of_to (S := Rᶜ) t fun i => on_perm.2 (On.mono (o i) fun x a b => a ((π i).injective (fix i _ (.inl b)) ▸ b))
  have one {ι : Type} [Finite ι] {Y Z} (t : Λ.To (ι := ι) Y Z) (e : ∀ i, rk (Y i) = 1) : rk Z = 1 := tendsto_nhds_unique t.tendsto_rk (by simp [e])
  replace p i := isPacking_iff_rk.1 ((p i).perm (π i))
  have e a : turn B (Λ.emb (X a)) = Λ.emb (perm g (X a)) := by
    have u : Λ.To (fun i => turn (perm (π i) (A i)) (X a)) (turn B (Λ.emb (X a))) :=
      ((Limit.To.inter fun _ => t.comap _).inf (((Λ.to_emb (X a)).left _).comap _)).map _
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto (u.tendsto_dist (Λ.to_emb _)) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop) ?_)
    filter_upwards [Nat.hyperfilter_le_atTop (big.eventually_ge_atTop {a})] with i m
    have := d i ⟨a, m (by simp)⟩
    rw [← (perm (π i)).dist_eq, map_turn, On.fixed (On.inr (On.inl (oX a))) (fix i), On.fixed (On.inr (On.inr (On.image (oX a) g))) (fix i)] at this
    exact this.le
  have := neBot_copies Λ
  obtain ⟨c, b, x⟩ := ((Λ.emb.eventually_dom B).and (eventually_countable_forall.2 fun a =>
    (Λ.emb.eventually_dom (Λ.emb (X a))).and (Λ.emb.eventually_fix (X a)))).exists
  refine ⟨c B, c.neutral b nB, on_copy c b oB, isPacking_iff_rk.2 ?_, fun a => ?_⟩
  · simp only [← c.emb.map_map _ b, c.emb.rk_eq b, c.emb.rk_eq (c.dom.map b)]
    exact ⟨one t fun i => (p i).1, one (t.map _) fun i => (p i).2.1, one (t.map _) fun i => (p i).2.2⟩
  have d := (x a).1
  simpa (disch := (intros; in_class)) [turn, pack, packAlong, Λ.emb.map_perm, c.map_perm, (x a).2] using congrArg (c ·) (e a)

theorem exactSwaps : (Neutral : Class L).ExactSwaps := fun g R r f ι _ X => by
  obtain ⟨A, n, o, p, e⟩ := exists_swap (fun _ : Unit => X) g r f
  refine ⟨A, n, o, eq_of_le_of_rk_le le_top (by simp [isPacking_iff_rk.1 p]), p.2, p.3, p.4, rel_ext fun x y => ?_⟩
  simp only [rel_inf, rel_comap_fst, rel_comap_snd, ← e ()]
  refine and_congr_right fun m => Iff.symm (((p.along ι).mem_pack_iff (x := fun i => x i.1) (mem_packAlong.2 fun i => ?_)).trans (by simp))
  convert mem_comap.1 (mem_inter.1 m i) using 1; ext (_ | _) <;> simp

end RankTwoForms.Integers.Minkowski
