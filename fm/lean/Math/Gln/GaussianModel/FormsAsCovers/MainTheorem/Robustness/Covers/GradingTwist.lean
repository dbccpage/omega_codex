import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Transport
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Toeplitz Finset Tests.Filtration
open Summit.Model (dim Matrices IsExactAt)
open Summit.Model.Over hiding IsOver loss thin
open Summit.Model.Matrices (glue)
open RamanujanBound (Axes Koszul.sign)
local notation "I" => ℕ × ℕ × ℕ

variable {P α β : Type} [Divisors P] [Fintype α] [Fintype β] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {g : P → ℝ}

variable (X) in
structure Rating where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  [countable : Countable E]
  Has : X.F → E → Prop
  exp (n : ℕ) : X.E n →+ E
  const (c : X.k) : Has (emb X.k X.F c) 0
  scalar (n : ℕ) (ψ : X.E n) : Has ((X.chart n).x ψ) (exp n ψ)
  bases (n : ℕ) : ∀ᶠ i in late, ∀ b ∈ (X.chart n).base i, ∃ w, Has b w
  lift {G : Type} [OpField G] (j : X.F →ₒ G) (t : AddChar E G) : (∀ (g : 𝔖) φ, g • t φ = t φ) → FormsAsCovers.Cover.Model.Independent j t → ∃ Δ : X.F →ₒ G, ∀ ⦃f w⦄, Has f w → Δ f = j f * t w

attribute [instance] Rating.group Rating.module Rating.countable

instance (S : Rating X) : DecidableEq S.E := Classical.decEq _

structure Rating.Twisted (S : Rating X) (Z : Shifts Y.C S.E) extends Twist Y where
  even : J = TestsBoundedBy.even
  same (c : X.k) : change.j c = Y.flat.change.j c
  has {f w} : S.Has f w → toTwist.HasWeight Z f w

instance (S : Rating X) (Z : Shifts Y.C S.E) : Nonempty (S.Twisted Z) := by
  have R := Line.rational X.k X.F S.E
  have R' := Line.rational Y.flat.K Y.flat.F S.E
  obtain ⟨Δ, h⟩ := S.lift (emb X.F R.G) R.x R.fixed R.independent
  obtain ⟨ψ, rank, old, new⟩ := Z.exists_hom R'
  let c := (Change.same Δ fun a => (h (S.const a)).trans (.trans (by simp) (R.const a))).trans (R.lift R' Y.flat.change)
  have key {f w} (h : Δ f = emb X.F R.G f * R.x w) : ψ (c.hom f) = ev (Y.flat.change.hom f) * od (emb Y.flat.K Y.flat.F (Z.op w)) := by
    change ψ ((R.lift R' Y.flat.change).hom (Δ f)) = _
    rw [h, map_mul, map_mul, R.lift_hom_emb, R.lift_x, old, new]
  refine ⟨⟨R'.G, c, ψ, rank, TestsBoundedBy.even, fun a => by rw [← R'.const, old]; exact (map_ev ..).symm, fun n => (S.bases n).mono fun i k D => ?_⟩,
    rfl, DFunLike.congr_fun (R.lift_j R' Y.flat.change), fun k => key (h k)⟩
  rintro _ ⟨_, ⟨φ, -, rfl⟩, b, m, rfl⟩
  obtain ⟨w, k⟩ := k b m
  refine ⟨_, (key (w := S.exp n φ + w) ?_).trans (congrArg _ (map_oddEmbedding ..).symm)⟩
  change Δ ((X.chart n).x φ * b) = emb X.F R.G ((X.chart n).x φ * b) * _
  rw [map_mul, map_mul, h (S.scalar n φ), h k, AddChar.map_add_eq_mul, (R.commute ..).mul_mul_mul_comm]

variable (L : Flat fun _ => M) {a : α → Deg H} {b : β → Deg H} {s : ∀ n, Finset (X.E n)} {Q : ∀ n, Val (X.E n) → ℝ} (near : X.Near g Q) (le : ∀ n, ∀ φ ∈ s n, ∀ G : Val _, G φ ≤ Q n G)
  {S : Rating X} {Z : Shifts Y.C S.E} (T : S.Twisted Z) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M)

theorem Rating.Twisted.ring_toric (c) : T.ring (toric T.base s c) = mk₃ fun q => ∑ φ : s q.1,
    ev (ground Y ((X.chart q.1).x φ) * constant Y (c q.1 φ q.2.1)) * emb Y.C Y.Fn (od (Z.κ q.2.2 (slide _ (S.exp q.1 φ)))) := by
  rw [toric_eq]
  refine T.ring_eq fun n k => ?_
  dsimp only
  refine .trans ?_ (congrArg _ (sum_fn univ fun (φ : s n) j =>
    ev (ground Y ((X.chart n).x φ) * constant Y (c n φ k)) * emb Y.C Y.Fn (od (Z.κ j (slide _ (S.exp n φ))))))
  rw [map_sum, map_sum, ← sum_coe_sort]
  refine sum_congr rfl fun φ _ => ?_
  rw [map_mul, (T.has (S.scalar n φ)).terms, T.const, T.even, T.same, show Y.flat.change.j (c n φ k) = UltraPower.mk late fun _ => Y.full.change.j (c n φ k) from rfl, move_mk, emb_mk, ← map_mul]
  refine congrArg _ (funext fun j => show _ * emb Y.C Y.Fn (ev _) = _ from ?_)
  simp only [map_mul, map_oddEmbedding, map_ev]; exact (commute_evenEmbedding_oddEmbedding ..).symm.right_comm _

include near le big thick in
theorem Rating.Twisted.mapRank_le {c : β → α → Coefficients X} (deg : ∀ j i, g ≤ (b j - a i).1 ∨ c j i = 0) (plain : ∀ j, Summit.Model.Over.IsOver M (b j)) :
    mapRank (fun j i => mul L.mod (a i) (b j) (toric Y.flat s (c j i))) ≤ mapRank fun j i => mul (T.mod L) (a i) (b j) (toric T.base s (c j i)) := by
  have mem (Y : X.Over) j i : toric Y s (c j i) ∈ Y.all.sec ↑(b j - a i) := (deg j i).elim (Y.sec_le · (toric_mem near le ..)) fun e => by rw [e, map_zero]; exact zero_mem _
  rw [mapRank_flat L (mem _), T.mapRank_eq L (mem _)]
  generalize e : wideRank L a b (fun j i => Y.flat.fn (toric Y.flat s (c j i))) = x
  refine le_of_tendsto (((by fun_prop : Continuous fun ε => (1 - ε) * (x - Fintype.card α * ε)).tendsto' 0 x (by simp)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε ⟨p, one⟩
  choose η η0 onto using fun i => exists_onto L big thick (a i) p
  obtain ⟨δ, small, z : 0 < δ⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (η0 i)).and self_mem_nhdsWithin).exists
  obtain ⟨σ, y, t, unit, null, h⟩ := exists_numerators (Y := Y) near le (big.smul z) (Set.countable_range fun k : β × α × Σ q : I, s q.1 => constant Y (c k.1 k.2.1 _ k.2.2.2.1 k.2.2.1.2.1))
  have wide {σ : I → Y.Fn} (m : ∀ q, σ q ∈ Y.secs (δ • H.1)) : mk₃ σ ∈ Y.wideSec (δ • H.1) := by
    choose s m e using m; exact funext e ▸ (NearSection₂.of_mem big m).mem big (big.smul z).convex
  let A (q : I) (φ : s q.1) j i := t q φ * constant Y (c j i q.1 φ q.2.1)
  have sec q φ j i : A q φ j i ∈ Y.secs ↑(b j - lower (a i) δ) := by
    obtain l | e := deg j i
    · obtain ⟨u, m, e⟩ := ((h q).2.2 φ φ.2).1
      exact Submodule.smul_mem _ (MulOpposite.op (Y.full.change.j _)) ⟨u, Y.sec_le (by rw [sub_lower]; exact add_le_add l le_rfl) m, e⟩
    · simp [A, e, constant]
  have close q (φ : s q.1) j i : y q ∣ ground Y ((X.chart q.1).x φ) * constant Y (c j i q.1 φ q.2.1) * σ q - A q φ j i := by
    rw [((h q).2.1 (constant Y (c j i q.1 φ q.2.1)) ⟨(j, i, ⟨q, φ⟩), rfl⟩).right_comm, ← sub_mul, show ground Y ((X.chart q.1).x φ) * σ q = _ from (Y.full.variety q.1).commute_x φ (σ q)]
    exact ((h q).2.2 φ φ.2).2.mul_right _
  have first := wideRank_le L (a' := fun i => lower (a i) δ) (fun j i => fn_mem_wideSec (mem _ j i)) fun i => (sub_lower_self (a i) δ).symm ▸ wide (h · |>.1)
  have second := wideRank_mul L (a' := fun i => lower (a i) δ) (fun j i => T.ring_mem (mem _ j i)) (fun _ => Y.wide.one_mem_sub _)
    fun i => (sub_lower_self (a i) δ).symm ▸ wide (σ := (ev <| σ ·)) fun q => move_mem_sections_of_mem _ (h q).1
  have left j i : Y.flat.fn (toric Y.flat s (c j i)) * mk₃ σ = mk₃ fun q => ∑ φ, A q φ j i := by
    rw [flat_toric, ← map_mul]
    refine mk₃_eq_iff.2 (squeeze_zero (by simp) (fun q => rank_le_of_dvd ?_) null)
    rw [Pi.mul_apply, sum_mul, ← sum_sub_distrib]; exact dvd_sum fun φ _ => close ..
  have right j i : 1 * T.ring (toric T.base s (c j i)) * mk₃ (ev <| σ ·) = mk₃ fun q => ∑ φ, ev (A q φ j i) * emb Y.C Y.Fn (od (Z.κ q.2.2 (slide _ (S.exp q.1 φ)))) := by
    rw [one_mul, T.ring_toric, ← map_mul]
    refine mk₃_eq_iff.2 (squeeze_zero (by simp) (fun q => (rank_le_of_dvd ?_).trans (norm_ev (y q)).le) null)
    rw [Pi.mul_apply, sum_mul, ← sum_sub_distrib]
    exact dvd_sum fun φ _ => by rw [map_oddEmbedding, (commute_evenEmbedding_oddEmbedding (σ q) _).symm.right_comm, ← sub_mul, ← map_mul, ← map_sub]; exact (map_dvd ev (close ..)).mul_right _
  have mid := le_of_tendsto_of_tendsto ((tendsto_wideRank L fun q j i => sum_mem (t := univ) fun φ _ => sec q φ j i).const_mul (1 - ε))
    (tendsto_wideRank L (z := fun q j i => ∑ φ, ev (A q φ j i) * emb Y.C Y.Fn (od (Z.κ q.2.2 (slide _ (S.exp q.1 φ)))))
      fun q j i => sum_mem fun φ _ => Submodule.smul_mem _ (MulOpposite.op _) (move_mem_sections_of_mem _ (sec q φ j i)))
    (eventually_threefoldUltrafilter.2 (.of_forall fun n => eventually_pair_iff_eventually_eventually.2 (.of_forall fun k => (Z.folner ((s n).image (S.exp n)) p).mono fun j h =>
      wideRank_slide L h one (Z.nonempty j) _ (fun φ : s n => mem_image_of_mem _ φ.2) plain (sec (n, k, j)))))
  simp only [left, right] at first second
  grw [sum_le_card_nsmul _ _ ε fun i _ => sub_le_iff_le_add'.2 ((onto i δ (small i)).2 _ (wide (h · |>.1)) (by simp [isUnit_iff_rank.1 unit, (η0 i).le])), e] at first
  exact (mul_le_mul_of_nonneg_left (by simpa [add_comm] using first) (sub_nonneg.2 one)).trans (mid.trans second)

end FormsAsCovers.Summit.Transport
