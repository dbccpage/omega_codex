import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.DisjointArcs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.MaximumPrinciple

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology RankTwoForms.Integers.Orbits Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {α : Type} {v M r σ c d ε δ η ρ : ℝ} {θ : Adele} {g : G}

theorem fine_arc {a S} (h : a ∈ F.integralSequences) (θ : Adele) (j : Angle.Jordan S) (n : ∀ z ∈ S, ‖z - θ‖ ≤ δ) (o : r ∈ Set.Icc 0 ε) :
    (⟨a, F.arc θ S, θ, MeasureTheory.volume.real S, r⟩ : F.Cell).Fine ε δ := ⟨h, F.density_arc θ j, o, .of_forall fun _ _ => RayPrime.norm_of_mem_arc n⟩

theorem exists_mass {S : Set α} (h : S.Infinite) (z : 0 ≤ v) (p : 0 < ε) (q : 0 < δ) : ∃ t : Finset α, ↑t ⊆ S ∧ ∃ r ∈ Set.Icc 0 ε, ∑ _a ∈ t, r * δ = v := by
  obtain ⟨n, l⟩ := exists_nat_gt (v / δ / ε)
  obtain ⟨t, m, rfl⟩ := h.exists_subset_card_eq n
  have : (0 : ℝ) < #t := lt_of_le_of_lt (by positivity) l
  exact ⟨t, m, v / δ / #t, ⟨by positivity, (div_le_comm₀ this p).2 l.le⟩, by rw [sum_const, nsmul_eq_mul]; field⟩

variable [Countable F.I] {P : F.Polys} {A : F.Pt → F.K.Sub Unit} {a : α → F.I → Qbar} {T : F.K.Sub (Unit ⊕ Unit)}

namespace Polys

theorem RankLe.mono {A' M' r' ε'} (h : P.RankLe A g v M r ε) (l : A ≤ A') (m : M' ≤ M) (k : r ≤ r') (e : ε' ≤ ε) : P.RankLe A' g v M' r' ε' :=
  Eventually.mono h fun _ h κ _ _ s x f n => (excess_mono₃ le_rfl (Finset.inf_mono_fun fun _ _ => Lin.Map.preimage_mono _ fun _ h => Lin.Sub.mem_pow.2 fun i =>
    l _ (Lin.Sub.mem_pow.1 h i))).trans ((h κ s x (fun a m => { f a m with order := ⟨(f a m).order.1, (f a m).order.2.trans e⟩ }) (n.trans m)).trans k)

theorem Spread.eventually_lt (s : P.Spread a) (o : ∀ z, On P.low.sitesᶜ (A z)) (h : ∀ n : ℕ, ∃ ε > 0, P.RankLe A g n n (σ * n + c) ε) (θ) (l : ρ < 1 - σ) :
    ∀ᶠ x in cofinite, ρ < rk (A (F.dir (g * slide θ) (a x))) := by
  by_contra bad
  obtain ⟨n, k⟩ := exists_lt_nsmul (sub_pos.2 l) c
  obtain ⟨ε, p, h⟩ := h n
  obtain ⟨δ, h, q⟩ := (Eventually.and h (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨U, jo, q, near⟩ := Angle.exists_jordan θ q.1
  obtain ⟨t, m, r, z, e⟩ := exists_mass bad n.cast_nonneg p q
  have f x := fine_arc (s.int x) θ jo near z
  specialize h (Fin n) t _ (fun x _ => f x) e.le
  have := (P.high.rk_sections_le (κ := Fin n) (A := fun x => A (F.dir (g * slide θ) (a x))) (fun x _ => F.isMonic_modulus (s.int x) (f x).density z.1)
    ((s.coprime θ jo z.1).set_pairwise _) e (by simp) fun _ => P.sites_high ▸ o _).trans
      (sum_le_sum fun x k => mul_le_mul_of_nonneg_left (not_lt.1 (m k)) (mul_nonneg z.1 q.le))
  rw [← sum_mul, e] at this
  rw [excess_eq_rank_sub_rank_inf₂, P.high.rk_polys n.cast_nonneg (by simp)] at h
  rw [nsmul_eq_mul] at k
  simp only [cell] at h
  linarith

theorem Spread.rankLe (s : P.Spread a) (o : ∀ z, On P.low.sitesᶜ (A z)) (oT : On P.low.sitesᶜ T) (z : 0 ≤ v) (p : 0 < ε) (e : 0 < η) (pos : 0 ≤ σ + d)
    (h : ∀ u ∈ Set.Icc 0 v, P.RankLe A g u (M + v) (σ * u + c) ε)
    (many : ∀ γ > 0, ∃ᶠ x in cofinite, rk (A (F.dir (g * slide θ) (a x))) - rk (T.relImage (A (F.dir (g * slide θ) (a x)))) ≤ d + γ) :
    P.RankLe (fun z => T.relImage (A z)) g v M ((σ + d) * v + c + η) ε := by
  obtain ⟨γ, γ0, lγ⟩ := exists_pos_mul_lt e v
  filter_upwards [(eventually_all_finset (Iic ⌈v⌉₊)).2 fun (n : ℕ) _ => h (min v n) ⟨le_min z n.cast_nonneg, min_le_left ..⟩, Ioc_mem_nhdsGT one_pos] with δ h q κ _ β S x f m
  specialize h (min ⌈v⌉₊ (Nat.card κ)) (by simp) κ (α := β ⊕ α)
  rw [Nat.cast_min, ← min_assoc, min_eq_left (Nat.le_ceil v)] at h
  have eq : P.high.polys κ v = P.high.polys κ (min v (Nat.card κ)) := by
    obtain l | l := le_total v (Nat.card κ)
    · rw [min_eq_left l]
    · rw [min_eq_right l, P.high.polys_eq_top l, P.high.polys_eq_top le_rfl]
  have u0 := le_min z (Nat.card κ).cast_nonneg
  have u1 := min_le_left v (Nat.card κ)
  have u2 := min_le_right v (Nat.card κ)
  generalize min v (Nat.card κ) = u at *
  obtain ⟨U, jo, q, near⟩ := Angle.exists_jordan θ q.1
  obtain ⟨t, n, r, w, k⟩ := exists_mass (frequently_cofinite_iff_infinite.1 (many γ γ0)) u0 p q
  let y := Sum.elim x fun j => ⟨a j, F.arc θ U, θ, MeasureTheory.volume.real U, r⟩
  have fine : ∀ j ∈ S.disjSum t, (y j).Fine ε δ := Sum.forall.2 ⟨fun j m => f j (inl_mem_disjSum.1 m), fun j _ => fine_arc (s.int j) θ jo near w⟩
  specialize h _ y fine (by rw [sum_disjSum]; exact add_le_add m (k.trans_le u1))
  have := P.high.excess_relImage_le₂ (κ := κ) (s := S.disjSum t) (t := t.map .inr) (A := fun j => A (F.dir (g * slide (y j).angle) (y j).origin))
    (m := fun j => F.modulus (y j).origin (y j).set (y j).order) (μ := fun j => (y j).order * (y j).length)
    (by rw [coe_map]; exact Set.Pairwise.image ((s.coprime θ jo w.1).set_pairwise _)) ((sum_map ..).trans k) u2 (fun _ => P.sites_high ▸ o _)
    (fun j m => F.isMonic_modulus (fine j m).int (fine j m).density (fine j m).order.1) (map_subset_iff_subset_preimage.2 fun j => by simp) (P.sites_high ▸ oT)
  rw [sum_map] at this
  have b := sum_le_sum fun j (m : j ∈ t) => mul_le_mul_of_nonneg_left (n m) (mul_nonneg w.1 q.le)
  rw [← sum_mul, k] at b
  refine le_trans (excess_mono₃ eq.le (Finset.le_inf fun j m => ?_)) (this.trans ((add_le_add h b).trans (by nlinarith)))
  exact Finset.inf_le_of_le (inl_mem_disjSum.2 m) le_rfl

@[simps b moves] def _root_.RankTwoForms.Integers.Orbits.Bounds.piece (B : Bounds) : Bounds :=
  { B with order := fun M η => B.order (2 * M) (η / 2), order_pos := fun _ _ p => B.order_pos _ (half_pos p) }

variable {B : Bounds}

theorem System.off (h : P.System A B) (z) : On P.low.sitesᶜ (A z) := let ⟨_, _, d, o⟩ := h.on; On.compl (o z) d

theorem System.relImage (h : P.System A B) (oT : On P.low.sitesᶜ T) : P.System (fun z => T.relImage (A z)) B.piece := by
  have o (z) : On P.low.sitesᶜ (T.relImage (A z)) := Class.relImage _ oT (h.off z)
  have one (g : G) : g * slide 0 = g := by simp
  have bound {g α} {a : α → F.I → Qbar} {θ : Adele} {ρ : ℝ} (s : P.Spread a) (t : Tendsto (fun x => rk (A (F.dir (g * slide θ) (a x)))) cofinite (𝓝 (1 - rank A g)))
      (f : ∀ r < ρ, ∃ᶠ x in cofinite, r ≤ rk (T.relImage (A (F.dir (g * slide θ) (a x))))) {M η v} (p : 0 < η) (m : v ∈ Set.Icc 0 M) :
      P.RankLe (fun z => T.relImage (A z)) g v M ((1 - ρ) * v + B.b + η) (B.piece.order M η) := by
    have l : ρ ≤ 1 := le_of_forall_lt_imp_le_of_dense fun r l => (f r l).exists.elim fun _ h => h.trans (rk_le_one _)
    refine (s.rankLe (σ := rank A g) (c := B.b + η / 2) (d := 1 - rank A g - ρ) (θ := θ) h.off oT m.1 (B.piece.order_pos M p) (half_pos p) (by linarith)
      (fun u k => (h.rankLe g (half_pos p) ⟨k.1, by linarith [k.2, m.1, m.2]⟩).mono le_rfl (by linarith [m.2]) (add_assoc ..).le le_rfl)
      fun γ q => ?_).mono le_rfl le_rfl (by linarith) le_rfl
    exact ((f (ρ - γ / 2) (by linarith)).and_eventually (t.eventually_le_const (lt_add_of_pos_right _ (half_pos q)))).mono fun _ h => by linarith [h.1, h.2]
  have key (g) : ∃ ρ, (∀ r < ρ, ∃ᶠ k in cofinite, r ≤ rk (T.relImage (A (F.fixed (g * slide 0) k)))) ∧ ∀ {α} {a : α → F.I → Qbar} {θ : Adele}, P.Spread a →
      Tendsto (fun x => rk (A (F.dir (g * slide θ) (a x)))) cofinite (𝓝 (1 - rank A g)) →
        Tendsto (fun x => rk (T.relImage (A (F.dir (g * slide θ) (a x))))) cofinite (𝓝 ρ) := by
    obtain ⟨ρ, -, c⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_mapClusterPt (f := cofinite) (u := fun k => rk (T.relImage (A (F.fixed (g * slide 0) k))))
      (tendsto_principal.2 (.of_forall fun _ => ⟨rk_nonneg _, rk_le_one _⟩))
    have f r (l : r < ρ) := c.frequently (le_mem_nhds l)
    refine ⟨ρ, f, fun {α a θ} s t => tendsto_order.2 ⟨fun r l => ?_, fun r l => by_contra fun n => ?_⟩⟩
    · exact s.eventually_lt (σ := 1 - ρ) o (fun n => ⟨_, B.piece.order_pos n one_pos,
        add_assoc _ B.b 1 ▸ bound P.spread_fixed (h.tendsto_rk g 0) f one_pos ⟨n.cast_nonneg, le_rfl⟩⟩) θ (by linarith)
    · have := P.spread_fixed.eventually_lt (σ := 1 - r) (ρ := (ρ + r) / 2) o (fun k => ⟨_, B.piece.order_pos k one_pos, add_assoc _ B.b 1 ▸
        bound s t (fun _ l => (not_eventually.1 n).mono fun _ n => l.le.trans (not_lt.1 n)) one_pos ⟨k.cast_nonneg, le_rfl⟩⟩) 0 (by linarith)
      exact ((c.frequently (gt_mem_nhds (left_lt_add_div_two.2 l))).and_eventually this).exists.elim fun _ h => h.1.not_gt h.2
  choose ρ f t using key
  have e (g) : rank (fun z => T.relImage (A z)) g = 1 - ρ g :=
    congrArg _ (Tendsto.limUnder_eq (by simpa only [one, Nat.cofinite_eq_atTop] using t g P.spread_fixed (h.tendsto_rk g 0)))
  refine ⟨?_, fun g θ => by simpa [e] using t g P.spread_fixed (h.tendsto_rk g θ), fun g _ a i d => ?_,
    fun g z p m => (dist_relImage ..).trans (by simpa using h.near g z p m), fun g z _ _ t => congrArg _ (h.slides g z t),
    fun g _ _ _ => e g ▸ bound P.spread_fixed (h.tendsto_rk g 0) (f g)⟩
  · obtain ⟨⟨S, c, d, k⟩, U, l, u, w⟩ := And.intro h.on oT
    exact ⟨S ∪ U, c.union u, Set.disjoint_union_right.2 ⟨d, Set.subset_compl_iff_disjoint_left.1 l⟩, fun z => Class.relImage _ ⟨U, le_sup_right, u, w⟩ (On.inl (k z))⟩
  · simpa [e, one] using t g (θ := 0) (P.spread_of_apart i d) (by simpa only [one] using h.tendsto_orbits g i d)

end Polys
end RankTwoForms.Points.Far
