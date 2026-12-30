import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.MeanOfGradings

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P P' : L.Sub Unit}
  {ι : Type} [Fintype ι] {η : ℝ} {g : ℕ → Laurent.Sym} {π : ℕ → L.Sub Unit} {n m : ℕ}

omit [Tensor L] [Complete L] [Products L] in
theorem range_mul_idem {p c : Op L} (i : p * p = p) (k : c * c = c) (h : Commute p c) : (p * c).range = p.range ⊓ c.range :=
  le_antisymm (le_inf Op.range_mul_le (h.eq ▸ Op.range_mul_le)) fun v m =>
    Op.mem_range.2 ⟨v (), by rw [Op.mul_apply, (Op.mem_range_idem k).1 m.2, (Op.mem_range_idem i).1 m.1]⟩

omit [Complete L] [Products L] in
theorem on_range {S} {c : Op L} (l : Lies S c) : On S c.range := Class.map _ (Op.lies_iff.1 l)

def Embeds (p : Op L) (α β : Fin m → Op L) : Prop := ∀ t u, β t * α u * p = if t = u then p else 0

theorem NearIso.amplify {p p' : Op L} {x x' : ι → Op L} {α β α' β' : Fin m → Op L} (h : NearIso η p p' x x') (t : IsTuple p x) (t' : IsTuple p' x')
    (e : Embeds p α β) (e' : Embeds p' α' β') :
    NearIso (m * η) (∑ s, α s * p * β s) (∑ s, α' s * p' * β' s) (fun i => ∑ s, α s * x i * β s) fun i => ∑ s, α' s * x' i * β' s := by
  have d {p : Op L} {α β : Fin m → Op L} (e : Embeds p α β) s : β s * α s * p = p := by simpa using e s s
  have o {p : Op L} {α β : Fin m → Op L} (e : Embeds p α β) : Pairwise fun s u => α s * p * β s * (α u * p * β u) = 0 := fun s u n => by
    simpa [mul_assoc, n] using congrArg (α s * p * · * β u) (e s u)
  simpa using NearIso.sum (fun s => (((conj t (d e s)).2.trans h t.idem).trans (conj t' (d e' s)).1 t'.idem)) (fun s => t.conj (d e s))
    (fun s => t'.conj (d e' s)) (o e) (o e')

variable (d : Pairwise (Disjoint on fun s => g s '' M.sites)) (o : ∀ s, On M.sites (π s))
include d o

omit [Complete k] [Products k] [Complete L] [Products L] in
theorem on_others {s} {F : Finset ℕ} (h : s ∉ F) : On (g s '' M.sites)ᶜ (F.inf fun i => perm (g i) (π i)) :=
  Class.finsetInf _ fun i m => On.mono (On.image (o i) (g i)) (d (ne_of_mem_of_not_mem m h)).subset_compl_right

theorem rk_product : rk (product g π n) = ∏ s ∈ range n, rk (π s) := by
  induction n with
  | zero => simp [product]
  | succ n h =>
    rw [prod_range_succ_comm, ← h, product, range_add_one, inf_insert, Indep.rk_inf ⟨_, On.image (o n) (g n), on_others d o notMem_range_self⟩]
    simp [product]

variable {G : Grading (up j '' (M.pow g n).ring) (product g π n)} (steps : ∀ l, ∃ D, Definable (M.pow g n).ring D ∧ G.step l = product g π n ⊓ j D)
include steps

theorem exists_splits (s : Fin n) {c : Op L} (i : c * c = c) (l : Lies (M.pow g n).sitesᶜ c) (a : G.e ⫫ c) (z : π s ≠ P → c = 0) :
    ∃ Z, M.Splits j P Z G.n fun i => (g s)⁻¹ • (G.e i * c) := by
  obtain ne | rfl := ne_or_eq (π s) P
  · simp only [z ne, mul_zero, smul_zero]
    exact ⟨⊥, ⟨fun _ => .zero, fun _ _ _ => by simp⟩, by simp, Class.bot _, by simp, fun _ => by simpa using .bot⟩
  have back {Z : L.Sub Unit} (o : On (g s '' M.sites)ᶜ Z) : On M.sitesᶜ (perm (g s)⁻¹ Z) :=
    On.mono (On.image o _) (by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩)
  have oc := back (on_range (l.mono fun _ n m => n (Set.mem_iUnion.2 ⟨s, m⟩)))
  obtain ⟨O, oo, e⟩ : ∃ O, On M.sitesᶜ O ∧ perm (g s)⁻¹ (product g π n) = π s ⊓ O := ⟨_, back (on_others d o (notMem_erase s.1 (range n))), by
    conv_lhs => rw [product, ← insert_erase (mem_range.2 s.2), inf_insert, Hom.map_inf, ← perm_mul, inv_mul_cancel, perm_one]⟩
  have r l : (∑ i ∈ range l, (g s)⁻¹ • (G.e i * c)).range = perm (g s)⁻¹ (G.step l) ⊓ perm (g s)⁻¹ c.range := by
    rw [← smul_sum, ← sum_mul, Op.range_smul, range_mul_idem G.orth.isIdempotentElem_sum i (Apart.sum fun i _ => a.apply i).commute, Hom.map_inf]; rfl
  refine ⟨_, OrthogonalIdempotents.iff_mul_eq.2 fun u v => ?_, fun l => by simp [G.zero l], Class.inf _ oo oc, ?_, fun l => r l ▸ .inf_off ⟨?_, ?_⟩ oc⟩
  · rw [← smul_mul', (a.apply v).commute.symm.mul_mul_mul_comm, i, G.orth.mul_eq]; split <;> simp
  · rw [r, G.step_of_le le_rfl, e, inf_assoc]
  · obtain ⟨D, h, k⟩ := steps l
    refine ⟨_, (M.definable_off oo).inf ((h.map (B := M.ring) (perm (g s)⁻¹) fun a m => Subring.mem_iInf.1 m s).map j.toEmb
      fun a m => .inl ⟨a, m, rfl⟩), ?_⟩
    rw [k, Hom.map_inf, e, inf_assoc, j.map_perm]
  · refine ⟨g s ⁻¹' (M.pow g n).sites, (M.pow g n).countable.preimage (g s).injective, fun b m h => ?_⟩
    suffices g s • b ∈ (M.pow g n).ring by simpa [map_smul] using (G.keeps_step (l := l) ⟨_, this, rfl⟩).smul (g s)⁻¹
    refine Subring.mem_iInf.2 fun u => ?_
    obtain rfl | ne := eq_or_ne s u
    · simpa using m
    refine Mod.mem_of_lies _ ((h.image _).mono ?_)
    rintro _ ⟨x, h | h, rfl⟩ k
    exacts [Set.disjoint_left.1 (d (Fin.val_injective.ne ne)) ⟨x, h, rfl⟩ k, h (Set.mem_iUnion.2 ⟨u, k⟩)]

theorem exists_side (op : On M.sites P) (ne : P ≠ ⊥) {c : Fin n → Op L} (i : OrthogonalIdempotents c) (l : ∀ s, Lies (M.pow g n).sitesᶜ (c s))
    (a : ∀ s, G.e ⫫ c s) (z : ∀ s : Fin n, π s ≠ P → c s = 0) (one : m * (rk (product g π n) * ‖∑ s, c s‖) = rk P) {b : ι → Op L}
    (ob : ∀ u, Lies M.sites (b u)) :
    ∃ (α β : Fin m → Op L) (H : Grading ∅ P), Embeds (G.total * ∑ s, c s) α β ∧ (∀ l, M.Cuts j P (H.step l)) ∧
      H.total = ∑ t, α t * (G.total * ∑ s, c s) * β t ∧ ∀ u, H.gr (b u) = ∑ t, α t * (∑ s : Fin n, G.gr (g s • b u) * c s) * β t := by
  choose Z h using fun s => exists_splits d o steps s (i.idem s) (l s) (a s) (z s)
  have ob' (u : Option ι) : Lies M.sites (u.elim 1 b) := by cases u; exacts [.of_fixed smul_one, ob _]
  have ap s : G.total ⫫ c s := Apart.sum fun i _ => (a s).apply i
  have r s : rk P * rk (Z s) = rk (product g π n) * ‖c s‖ := by
    rw [← Indep.rk_inf ⟨_, op, (h s).off⟩, ← (h s).range_eq, Op.rk_range, ← smul_sum, rank_smul, ← sum_mul, ← G.norm_total]; exact (ap s).rank_mul
  obtain ⟨α, β, H, δ, cuts, e⟩ := M.exists_mean_copies (X := Fin m × Fin n) op (g ·.2) (fun x => h x.2) (mul_left_cancel₀ (rk_eq_zero.not.2 ne) <| by
    simp only [mul_sum, r]; rw [← one, norm_sum_orth i]; simp [Fintype.sum_prod_type, mul_sum]) ob'
  have right (α y : Fin n → Op L) (k : ∀ s, y s ⫫ c s) : (∑ s, α s * c s) * ∑ s, y s * c s = ∑ s, α s * y s * c s := by
    have this s u : α s * c s * (y u * c u) = α s * (c s * c u * y u) := by rw [(k u).commute.eq]; noncomm_ring
    simp [sum_mul_sum, this, i.mul_eq]; simp only [mul_assoc, (k _).commute.eq]
  have gr (u : Option ι) : H.gr (u.elim 1 b) =
      ∑ t, (∑ s, α (t, s) * c s) * (∑ s : Fin n, G.gr (g s • u.elim 1 b) * c s) * ∑ s, c s * β (t, s) := by
    have k (s : Fin n) : g s • u.elim 1 b ⫫ c s := ⟨_, ((ob' u).image _).mono (Set.subset_iUnion_of_subset s le_rfl), l s⟩
    rw [e, Fintype.sum_prod_type]; refine sum_congr rfl fun t _ => ?_
    rw [right _ (fun s => G.gr (g s • u.elim 1 b)) fun s => Apart.sum fun i _ => (((a s).apply i).mul (k s)).mul ((a s).apply i),
      sum_mul_sum_diag fun s u n => by beta_reduce; rw [mul_assoc, ← mul_assoc (c s), i.ortho n]; simp]
    refine sum_congr rfl fun s _ => ?_
    have this v : G.e v * c s * g s • u.elim 1 b * (G.e v * c s) = G.e v * g s • u.elim 1 b * G.e v * (c s * c s) := by
      rw [mul_assoc (G.e v), ← (k s).commute.eq, ← mul_assoc (G.e v), ((a s).apply v).commute.symm.mul_mul_mul_comm]
    simp only [this, ← sum_mul]; rw [Grading.gr]; simp only [mul_assoc]
  refine ⟨_, _, H, fun t u => ?_, cuts, by simpa [← mul_sum] using gr none, fun u => gr (some u)⟩
  have this x y : β x * (α y * G.total * c y.2) = if x = y then G.total * c y.2 else 0 := by
    simpa [Grading.total, mul_sum, sum_mul, mul_assoc] using sum_congr (s₁ := range G.n) rfl fun i _ => δ x y i
  rw [mul_assoc, mul_sum _ _ G.total, right _ _ ap, sum_mul_sum]
  simp only [mul_assoc (c _), this (t, _) (u, _)]
  split <;> simp [*, ← mul_assoc, ← (ap _).commute.eq]
  simp only [mul_assoc, (i.idem _).eq]

theorem Mod.sameFactors_of_relation (op : On M.sites P) (op' : On M.sites P') (ne : P ≠ ⊥) (r : rk P' = rk P) (ne' : product g π n ≠ ⊥)
    {e : Bool → Fin n → Op k} (i : ∀ b, CompleteOrthogonalIdempotents (e b)) (l : ∀ b s, Lies (M.pow g n).sitesᶜ (e b s)) (ap : ∀ b s, G.e ⫫ e b s)
    (z : ∀ s : Fin n, π s ≠ P → e true s = 0) (z' : ∀ s : Fin n, π s ≠ P' → e false s = 0) {a : ι → Op k} (oa : ∀ u, Lies M.sites (a u))
    (h : NearIso (η * rk (product g π n)) G.total G.total (fun x => G.gr (up j (∑ s, e true s * g s • a x)))
      fun x => G.gr (up j (∑ s, e false s * g s • a x))) : M.SameFactors j a (η * rk P) P P' := by
  have pos : 0 < rk (product g π n) := (rk_nonneg _).lt_of_ne' (by simpa)
  obtain ⟨m, big⟩ := exists_nat_gt (rk P / rk (product g π n))
  have m0 : (0 : ℝ) < m := big.trans_le' (div_nonneg (rk_nonneg _) pos.le)
  let y b x := G.gr (up j (∑ s, e b s * g s • a x))
  obtain ⟨U, u, lu⟩ := exists_lies (((G.total, G.total), y true, y false), G.e, e)
  obtain ⟨c, ci, cr, lc⟩ : ∃ c : Op L, c * c = c ∧ m * (rk (product g π n) * ‖c‖) = rk P ∧ Lies (U ∪ (M.pow g n).sites)ᶜ c := by
    obtain ⟨c, ci, cr⟩ := exists_idempotent (Op L) (div_nonneg (div_nonneg (rk_nonneg P) pos.le) m0.le) ((div_le_one m0).2 big.le)
    obtain ⟨γ, -, l⟩ := (Lies.of_fixed (x := (1 : Op L)) smul_one).exists_copy (u.union (M.pow g n).countable) (Nominal.lies c)
    exact ⟨γ • c, by rw [← smul_mul', ci], by rw [rank_smul, cr]; field_simp, l⟩
  obtain ⟨a1, a2⟩ := prod_apart.1 (lu.apart lc (by grind))
  rw [prod_apart] at a2
  have ae b s : Commute (up j (e b s)) c := ((up j).apart ((a2.2.apply b).apply s)).commute
  have ge b s : G.e ⫫ up j (e b s) := ((up j).apart (ap b s).symm).symm
  have sum b : ∑ s, up j (e b s) * c = c := by rw [← sum_mul, ← map_sum, (i b).complete, _root_.map_one, one_mul]
  have mean b x : ∑ s : Fin n, G.gr (g s • up j (a x)) * (up j (e b s) * c) = y b x * c := by
    simp only [y, map_sum, G.gr_sum, sum_mul]; refine sum_congr rfl fun s _ => ?_
    have k : g s • a x ⫫ e b s := ⟨_, ((oa x).image _).mono (Set.subset_iUnion_of_subset s le_rfl), l b s⟩
    rw [← k.commute.eq, ← mul_assoc]; congr 1
    simp only [Grading.gr, sum_mul, map_mul, map_smul, mul_assoc, ((ge b s).apply _).commute.eq]
  have side b {P} op ne z one := exists_side (m := m) (P := P) (c := fun s => up j (e b s) * c) d o steps op ne
    (OrthogonalIdempotents.iff_mul_eq.2 fun s t => by rw [(ae b t).symm.mul_mul_mul_comm, ci, ← map_mul, (i b).mul_eq]; split <;> simp)
    (fun s => (lying _ _).mul_mem ((up j).lies_iff.2 (l b s)) (lc.mono (by grind))) (fun s => ((ge b s).symm.mul a2.1.symm).symm) z one
    fun u => (up j).lies_iff.2 (oa u)
  simp only [sum, mean] at side
  obtain ⟨α, β, H, δ, cuts, t, x⟩ := side true op ne (fun s h => by simp [z s h]) cr
  obtain ⟨α', β', H', δ', cuts', t', x'⟩ := side false op' (by rwa [Ne, ← rk_eq_zero, r, rk_eq_zero]) (fun s h => by simp [z' s h]) (r ▸ cr)
  have tuple b (k : y b ⫫ c) : IsTuple (G.total * c) (y b · * c) := by
    have m {z} y (a : z ⫫ c) : y * c * (z * c) = y * z * c := by rw [a.commute.symm.mul_mul_mul_comm, ci]
    have t : G.total ⫫ c := Apart.sum fun i _ => a2.1.apply i
    exact ⟨by simp [m _ t], fun i => by rw [m _ (k.apply i)]; simp [y], fun i => by simp [m _ t, y]⟩
  refine M.sameFactors_of_cuts cuts cuts' ?_
  simp only [t, t', x, x']
  refine ((h.times ci a1).amplify (tuple _ (prod_apart.1 (prod_apart.1 a1).2).1) (tuple _ (prod_apart.1 (prod_apart.1 a1).2).2) δ δ').mono ?_
  rw [← cr]; exact le_of_eq (by ring)

end FormsAsCovers.Tuples
