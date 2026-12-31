import Gln.GaussianModel.AllRanks.Variety.Defs

noncomputable section
namespace FormsAsCovers.Blur.Model
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety

def slow : Filter (ℕ → ℕ) := countableGenerate (.range fun B : (iteratedPairUltrafilter : Filter (ℕ × ℕ)).sets => {k | ∀ᶠ m in late, (k m, m) ∈ B.1})

instance : CountableInterFilter slow := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem eventually_slow {p : ℕ → ℕ → Prop} (h : ∀ᶠ n in late, ∀ᶠ m in late, p n m) : ∀ᶠ k in slow, ∀ᶠ m in late, p (k m) m :=
  CountableGenerateSets.basic ⟨⟨{q | p q.1 q.2}, eventually_pair_iff_eventually_eventually.2 h⟩, rfl⟩

instance : slow.NeBot := forall_mem_nonempty_iff_neBot.1 fun s m => by
  classical
  obtain ⟨S, sub, c, l⟩ := mem_countableGenerate_iff.1 m
  refine Set.Nonempty.mono l ?_
  obtain rfl | ne := S.eq_empty_or_nonempty
  · simp
  obtain ⟨A, rfl⟩ := c.exists_eq_range ne
  choose B e using Set.range_subset_iff.1 sub
  have (J : ℕ) : ∃ n, ∀ᶠ m in late, ∀ j ≤ J, (n, m) ∈ (B j).1 :=
    (eventually_pair_iff_eventually_eventually (p := fun q => ∀ j ≤ J, q ∈ (B j).1) |>.1 <| (Set.finite_Iic J).eventually_all.2 fun j _ => (B j).2).exists
  choose n h using this
  refine ⟨fun m => n (Nat.findGreatest (fun J => ∀ j ≤ J, (n J, m) ∈ (B j).1) m), Set.forall_mem_range.2 fun j => e j ▸ ?_⟩
  exact ((h j).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).mono fun m k =>
    Nat.findGreatest_spec (P := fun J => ∀ j ≤ J, (n J, m) ∈ (B j).1) k.2 k.1 j (Nat.le_findGreatest k.2 k.1)

theorem eventually_pos {α : Type*} {l : Filter α} [CountableInterFilter l] {p : ℝ → α → Prop} (h : ∀ ε > 0, ∀ᶠ k in l, p ε k)
    (mono : ∀ k ε δ, ε ≤ δ → p ε k → p δ k) : ∀ᶠ k in l, ∀ ε > 0, p ε k :=
  (eventually_countable_forall.2 fun n : ℕ => h _ (Nat.one_div_pos_of_nat (n := n))).mono fun k h _ q =>
    let ⟨n, l⟩ := exists_nat_one_div_lt q; mono k _ _ l.le (h n)

theorem tendsto_slow {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {g : ℕ → ℕ → α} (h : ∀ U ∈ l, ∀ᶠ n in late, ∀ᶠ m in late, g n m ∈ U) :
    ∀ᶠ k in slow, Tendsto (fun m => g (k m) m) late l := by
  obtain ⟨U, b⟩ := l.exists_antitone_basis
  exact (eventually_countable_forall.2 fun j => eventually_slow (h _ (b.mem j))).mono fun k h => b.1.tendsto_right_iff.2 fun j _ => h j

theorem tendsto_slow_nhds {g : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {c : ℝ} (h : ∀ n, Tendsto (g n) late (𝓝 (a n))) (k : Tendsto a late (𝓝 c)) :
    ∀ᶠ k in slow, Tendsto (fun m => g (k m) m) late (𝓝 c) :=
  tendsto_slow fun _ m => (k.eventually (eventually_mem_nhds_iff.2 m)).mono fun n m => h n m

theorem exists_tendsto {a : ℕ → ℝ} {B : ℝ} (h : ∀ n, a n ∈ Set.Icc 0 B) : ∃ c, Tendsto a late (𝓝 c) :=
  (isCompact_Icc.ultrafilter_le_nhds (late.map a) (le_principal_iff.2 (Eventually.of_forall (f := (late : Filter ℕ)) h))).imp fun _ => And.right

variable {F : Type} [OpField F]

def along (k : ℕ → ℕ) (x : ℕ → UltraPower F late) : UltraPower F late := .mk late fun m => (UltraPower.mk_surjective late (x (k m))).choose m

theorem along_mk (z : ℕ → ℕ → F) : ∀ᶠ k in slow, along k (fun n => .mk late (z n)) = .mk late fun m => z (k m) m :=
  (tendsto_slow_nhds (fun n => (UltraPower.mk_eq_mk late).1 (UltraPower.mk_surjective late (.mk late (z n))).choose_spec) tendsto_const_nhds).mono
    fun _ => (UltraPower.mk_eq_mk late).2

theorem exists_terms {ι : Type} (x : ι → UltraPower F late) : ∃ z : ι → ℕ → F, (fun n => .mk late (z n)) = x :=
  (UltraPower.mk_surjective late).comp_left x

theorem along_const (a : UltraPower F late) : ∀ᶠ k in slow, along k (fun _ => a) = a := by
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late a; exact along_mk fun _ => z

theorem along_add (x y : ℕ → UltraPower F late) : ∀ᶠ k in slow, along k (x + y) = along k x + along k y := by
  obtain ⟨x, rfl⟩ := exists_terms x; obtain ⟨y, rfl⟩ := exists_terms y
  filter_upwards [along_mk x, along_mk y, along_mk (x + y)] with k a b c
  rw [a, b, ← map_add]; exact .trans (congrArg _ (funext fun _ => (map_add ..).symm)) c

theorem along_mul (x y : ℕ → UltraPower F late) : ∀ᶠ k in slow, along k (x * y) = along k x * along k y := by
  obtain ⟨x, rfl⟩ := exists_terms x; obtain ⟨y, rfl⟩ := exists_terms y
  filter_upwards [along_mk x, along_mk y, along_mk (x * y)] with k a b c
  rw [a, b, ← map_mul]; exact .trans (congrArg _ (funext fun _ => (map_mul ..).symm)) c

theorem along_norm (x : ℕ → UltraPower F late) : ∀ᶠ k in slow, Tendsto (‖x ·‖) late (𝓝 ‖along k x‖) := by
  obtain ⟨c, t⟩ := exists_tendsto fun n => ⟨norm_nonneg (x n), GaussianFoundations.Laurent.rank_le_one _⟩
  obtain ⟨x, rfl⟩ := exists_terms x
  filter_upwards [along_mk x, tendsto_slow_nhds (fun n => UltraPower.tendsto_rank late (x n)) t] with k a b
  rwa [a, tendsto_nhds_unique (UltraPower.tendsto_rank late _) b]

end FormsAsCovers.Blur.Model
