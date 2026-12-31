import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.OperatorMeans
import Gln.GaussianModel.FormsAsCovers.RankModules.Defs

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

namespace Steps
open Finset Function Stable

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P P' : L.Sub Unit}
  {ι : Type} [Fintype ι] {η : ℝ} {g : ℕ → Laurent.Sym} {π : ℕ → L.Sub Unit} {n : ℕ}

structure Filtration (M : Mod k) (n : ℕ) (D : ℕ → k.Sub Unit) : Prop where
  mono : Monotone D
  zero : D 0 = ⊥
  last (l) : n ≤ l → D l = ⊤
  keeps : ∃ U : Set Site, U.Countable ∧ ∀ l, ∀ a ∈ M.ring, Lies (M.sites ∪ Uᶜ) a → Keeps a (D l)

theorem exists_fine (h : M.IsSub j P) {F : Finset (Op k)} (m : ∀ f ∈ F, f ∈ M.ring) (pos : 0 < η) {T : Set Site} (c : T.Countable) :
    ∃ (G : Grading (up j '' M.ring) P) (D : _), Lies (M.sites ∪ Tᶜ) G.e ∧ Ladder M D G.n ∧ G.step = (fun l => P ⊓ j (D l)) ∧
      ∀ f ∈ F, |‖G.gr (up j f)‖ - M.rank j P f| ≤ η := by
  obtain ⟨D, n, d, s⟩ := exists_ladder m pos
  obtain ⟨G, rfl, st⟩ := d.exists_induced h
  obtain ⟨g, fix, o⟩ := Stable.exists_copy M.countable c G.e
  have e' l : perm g (G.step l) = G.step l := by
    rw [st]; exact On.fixed (Class.inf _ h.lies (by simpa using (d.good l).lies)) fix
  let G' : Grading (up j '' M.ring) P := G.moved g (On.fixed h.lies fix) fun l => by rw [e']; exact G.keeps l
  have st : G'.step = fun l => P ⊓ j (D l) := st ▸ funext fun l => (G.step_moved ..).trans (e' l)
  refine ⟨G', D, o, d, st, fun f k => ?_⟩
  rw [G'.cost_norm_gr_eq_of_mem ⟨f, m f k, rfl⟩, st, abs_le, show G'.n = G.n from rfl]
  constructor <;> linarith [d.rank_le h (m f k), d.le_rank h (m f k) (s f k)]

theorem exists_side (d : Pairwise (Disjoint on fun s => g s '' M.sites)) (o : ∀ s, On M.sites (π s)) (op : On M.sites P) {A}
    (G : Grading A (product g π n)) {D} (ladder : Ladder (M.pow g n) D G.n) (steps : G.step = fun l => product g π n ⊓ j (D l)) {c : Fin n → Op k}
    (i : CompleteOrthogonalIdempotents c) (l : ∀ s, Lies (M.pow g n).sitesᶜ (c s)) (ap : ∀ s, G.e ⫫ up j (c s))
    (z : ∀ s : Fin n, π s ≠ P → c s = 0) {b : ι → Op L} (ob : ∀ u, Lies M.sites (b u)) :
    ∃ (D : ℕ → k.Sub Unit) (Z : _) (H : Grading ∅ (P ⊓ Z ⊓ j (D G.n))) (α β : Op L), Filtration M G.n D ∧ On M.sitesᶜ Z ∧ H.n = G.n ∧
      H.step = (fun l => P ⊓ Z ⊓ j (D l)) ∧ β * α = 1 ∧ ∀ u, H.gr (b u) = α * G.gr (∑ s, up j (c s) * g s • b u) * β := by
  obtain ⟨U, cU, lU⟩ := exists_lies fun (s : Fin n) i => (g s)⁻¹ • G.e i
  obtain ⟨h, -, lh⟩ := Stable.exists_copy Set.countable_empty (M.countable.union cU) c
  rw [Set.empty_union] at lh
  let w s := up j (h • c s)
  have iw : CompleteOrthogonalIdempotents w := (i.map (MulSemiringAction.toRingHom _ _ h)).map (up j).toRingHom
  have lw s : Lies _ (w s) := (up j).lies_iff.2 (lh.apply s)
  have ow s : Lies M.sitesᶜ (w s) := (lw s).mono (by grind)
  let R := lying (Op L) (M.sites ∪ U)
  have me (s : Fin n) i : (g s)⁻¹ • G.e i ∈ R := ((lU.apply s).apply i).mono Set.subset_union_right
  have mb u : b u ∈ R := (ob u).mono Set.subset_union_left
  have comm {x} (m : x ∈ R) s : Commute x (w s) := Apart.commute ⟨_, m, lw s⟩
  have (s : Fin n) : ∃ O, On M.sitesᶜ O ∧ perm (g s)⁻¹ (product g π n) = π s ⊓ O :=
    ⟨_, On.mono (On.image (on_others d o (notMem_erase s.1 (range n))) (g s)⁻¹) (by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩), by
      conv_lhs => rw [Tuples.product, ← insert_erase (mem_range.2 s.2), inf_insert, Hom.map_inf, ← perm_mul, inv_mul_cancel, perm_one]⟩
  choose O oo e using this
  let E l := mix (fun s => h • c s) fun s => perm (g s)⁻¹ (D l)
  have r l : (∑ i ∈ range l, ∑ s, w s * (g s)⁻¹ • G.e i).range = P ⊓ mix w O ⊓ j (E l) := by
    rw [sum_comm]; simp only [← mul_sum]
    rw [range_mean iw (fun s => comm (sum_mem fun i _ => me s i)) fun s => by rw [← smul_sum, ← smul_mul', G.orth.isIdempotentElem_sum.eq]]
    simp only [← smul_sum, Op.range_smul, show (∑ i ∈ range l, G.e i).range = _ from congrFun steps l, Hom.map_inf, e, mix_inf, E, map_mix, j.map_perm]
    rw [mix_congr (Y := fun s : Fin n => π s) (Y' := fun _ => P) fun s n => by simp [w, z s n], mix_const iw.complete fun s => keeps_of_lies op (ow s)]
  have back (s : Fin n) u : (g s)⁻¹ • G.gr (g s • b u) = ∑ i ∈ range G.n, (g s)⁻¹ • G.e i * b u * (g s)⁻¹ • G.e i := by
    simp only [Grading.gr, smul_sum, smul_mul', inv_smul_smul]
  obtain ⟨α, β, one, conj⟩ := exists_conj (c := fun s => up j (c s)) (y := fun (s : Fin n) u => G.gr (g s • b u)) (g := fun s => (g s)⁻¹) (h := h)
    (i.map (up j).toRingHom) (fun s => pi_apart.2 fun u => Apart.sum fun i _ => (((ap s).apply i).mul
      ⟨_, ((ob u).image _).mono (Set.subset_iUnion (fun s : Fin n => g s '' M.sites) s), (up j).lies_iff.2 (l s)⟩).mul ((ap s).apply i))
    fun s => ⟨M.sites ∪ U, lies_pi.2 fun u => show (g s)⁻¹ • G.gr (g s • b u) ∈ R from
      back s u ▸ sum_mem fun i _ => mul_mem (mul_mem (me s i) (mb u)) (me s i), by simpa only [w, map_smul] using lw s⟩
  have const {X} (m : ∀ a : Op k, Keeps a X) : mix (fun s => h • c s) (fun _ => X) = X :=
    mix_const (by rw [← smul_sum, i.complete, smul_one]) fun _ => m _
  refine ⟨E, mix w O, ⟨G.n, fun i => ∑ s, w s * (g s)⁻¹ • G.e i, OrthogonalIdempotents.iff_mul_eq.2 fun u v => ?_, fun l => by simp [G.zero l], r _, by simp⟩,
    α, β, ⟨fun _ _ l => mix_mono fun s => (perm _).mono (ladder.mono l), by simp [E, ladder.zero, const], fun l b => by simp [E, ladder.last l b, const], ?_⟩,
    on_mix ow oo, rfl, funext r, one, fun u => ?_⟩
  · rw [mean_mul iw.1 fun s => comm (me s u)]; simp only [← smul_mul', G.orth.mul_eq]; split <;> simp
  · obtain ⟨V, v, cV, lV⟩ := lh.exists_countable
    refine ⟨V ∪ ⋃ s : ℕ, g s ⁻¹' (M.pow g n).sites, cV.union (Set.countable_iUnion fun s => (M.pow g n).countable.preimage (g s).injective),
      fun t a m x => keeps_mix (fun s => (x.apart (lV.apply s) (by grind)).commute) fun s => ?_⟩
    suffices g s • a ∈ (M.pow g n).ring by simpa using ((ladder.good t).2 _ this).smul (g s)⁻¹
    refine Subring.mem_iInf.2 fun u => ?_
    obtain rfl | ne := eq_or_ne s u
    · simpa using m
    refine Mod.mem_of_lies _ ((x.image _).mono ?_)
    rintro _ ⟨y, k | k, rfl⟩ q
    exacts [Set.disjoint_left.1 (d (Fin.val_injective.ne ne)) ⟨y, k, rfl⟩ q, k (.inr (Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨u, q⟩⟩))]
  · have out s x : G.gr (up j (c s) * x) = up j (c s) * G.gr x := by
      simp only [Grading.gr, mul_sum, ← mul_assoc, ((ap s).apply _).commute.eq]
    have mid i : (∑ s, w s * (g s)⁻¹ • G.e i) * b u = ∑ s, w s * ((g s)⁻¹ • G.e i * b u) := by simp only [sum_mul, mul_assoc]
    simp only [G.gr_sum, out, ← conj, back]
    simp only [Grading.gr, mid, mean_mul iw.1 fun s => comm (mul_mem (me s _) (mb u))]
    rw [sum_comm]; simp only [mul_sum, w, map_smul]

theorem exists_filtrations [RamanujanBound.IsHard k] (closed : SeparablyClosed k) (h : M.IsSub j P) (h' : M.IsSub j P') (alike : Alike j M.ring P P')
    {a : ι → Op k} (mem : ∀ i, a i ∈ M.ring) (lies : ∀ i, Lies M.sites (a i)) (pos : 0 < η) :
    ∃ (n : ℕ) (D D' : _) (Z Z' : L.Sub Unit), Filtration M n D ∧ Filtration M n D' ∧ On M.sitesᶜ Z ∧ On M.sitesᶜ Z' ∧ 0 < rk Z ∧ rk Z' = rk Z ∧
      SameGraded (fun i => up j (a i)) (η * rk Z) n (fun l => P ⊓ Z ⊓ j (D l)) fun l => P' ⊓ Z' ⊓ j (D' l) := by
  have r := alike.rk_eq
  obtain rfl | ne := eq_or_ne P ⊥
  · obtain rfl : P' = ⊥ := by rw [← rk_eq_zero, ← r, rk_bot]
    obtain ⟨D, n, d, -⟩ := exists_ladder (M := M) (F := ∅) (by simp) pos
    have f : Filtration M n D := ⟨d.mono, d.zero, d.last, ∅, by simp, fun l a m _ => (d.good l).2 a m⟩
    let G : Grading ∅ (⊥ ⊓ ⊤ ⊓ j (D n)) := ⟨n, 0, ⟨fun _ => .zero, fun _ _ _ => by simp⟩, by simp, by simp, by simp⟩
    have s : G.step = fun l => ⊥ ⊓ ⊤ ⊓ j (D l) := funext fun l => by simpa using G.step_le (l := l)
    exact ⟨n, D, D, ⊤, ⊤, f, f, Class.top _, Class.top _, by simp, rfl, G, G, rfl, rfl, s, s, 0, by simp [rk_bot, pos.le]⟩
  obtain ⟨g, n, side, e, F, δ, d, i, l, z, m, p, rel⟩ := h.exists_relation ne mem lies pos
  let π s := if side s then P else P'
  have sub s : M.IsSub j (π s) := by simp only [π]; split <;> assumption
  have like s : Alike j M.ring P (π s) := by simp only [π]; split; exacts [.refl, alike]
  have size : rk (product g π n) = rk P ^ n := by simp [rk_product d (sub · |>.lies), ← (like _).rk_eq]
  obtain ⟨T, t, c, o⟩ := (lies_pi.2 fun b => lies_pi.2 (l b)).exists_countable
  obtain ⟨G, D, off, ladder, steps, near⟩ := exists_fine (M.isSub_product sub g n) m p c
  have iso := rel G size fun f n => by rw [M.rank_product_eq closed d (fun _ => h) sub like (m f n)]; exact near f n
  have one b {P} (op : On M.sites P) (z : ∀ s : Fin n, π s ≠ P → e b s = 0) :
      ∃ (D : ℕ → k.Sub Unit) (Z : _) (H : Grading ∅ (P ⊓ Z ⊓ j (D G.n))), Filtration M G.n D ∧ On M.sitesᶜ Z ∧ H.n = G.n ∧
      H.step = (fun l => P ⊓ Z ⊓ j (D l)) ∧ rk P * rk Z = rk (product g π n) ∧
      NearIso 0 G.total H.total (fun x => G.gr (up j (∑ s, e b s * g s • a x))) (fun x => H.gr (up j (a x))) ∧
      NearIso 0 H.total G.total (fun x => H.gr (up j (a x))) fun x => G.gr (up j (∑ s, e b s * g s • a x)) := by
    obtain ⟨D, Z, H, α, β, f, oz, hn, hs, inv, conj⟩ := exists_side d (sub · |>.lies) op G ladder steps (i b) (l b)
      (fun s => off.apart ((up j).lies_iff.2 ((o.apply b).apply s)) (by grind)) z (b := fun u : Option ι => u.elim 1 fun u => up j (a u))
      (Option.forall.2 ⟨.of_fixed smul_one, fun u => (up j).lies_iff.2 (lies u)⟩)
    have total : H.total = α * G.total * β := by simpa [← map_sum, (i b).complete] using conj none
    have gr x : H.gr (up j (a x)) = α * G.gr (up j (∑ s, e b s * g s • a x)) * β := by simpa [map_smul] using conj (some x)
    refine ⟨D, Z, H, f, oz, hn, hs, ?_, by simp only [total, gr]; exact NearIso.conj (G.isTuple _) (by rw [inv, one_mul])⟩
    have : ‖H.total‖ = ‖G.total‖ := total ▸ (rank_mul_le_mid ..).antisymm (by
      simpa only [mul_assoc, inv, ← mul_assoc β α, one_mul, mul_one] using rank_mul_le_mid β (α * G.total * β) α)
    rw [← Indep.rk_inf ⟨_, op, oz⟩]
    rw [H.norm_total, G.norm_total, f.last _ le_rfl] at this
    simpa using this
  obtain ⟨D, Z, H, f, oz, hn, hs, x, -, u⟩ := one true h.lies fun s n => z _ _ (by grind)
  obtain ⟨D', Z', H', f', oz', hn', hs', y, v, -⟩ := one false h'.lies fun s n => z _ _ (by grind)
  have p : 0 < rk P := (rk_nonneg P).lt_of_ne' (rk_eq_zero.not.2 ne)
  refine ⟨G.n, D, D', Z, Z', f, f', oz, oz', pos_of_mul_pos_right (x ▸ size ▸ pow_pos p n) p.le, mul_left_cancel₀ p.ne' (by rw [x, r, y]),
    H, H', hn, hn', hs, hs', ((u.trans iso G.total_idem).trans v G.total_idem).mono ?_⟩
  have := rk_nonneg Z
  grw [← x, rk_le_one P]; simp

end Steps
end FormsAsCovers.Labels
