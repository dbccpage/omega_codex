import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FreeSheaf

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix
open Free (act act_act IsNarrow)

local notation "I" => ℕ × ℕ × ℕ

variable {K F : Type} [OpField K] [OpField F] {u v w : ℝ × ℝ} {δ : ℝ} {z : Up F}

theorem Pads.IsPoly.exists_fraction [Consts K F] [Serves K F] {S : Pads K F} (h : S.IsPoly v z) (p : 0 < δ) :
    ∃ q, IsUnit q ∧ S.IsSample (δ, δ) q ∧ S.IsSample (v + (δ, δ)) (z * q) := by
  obtain ⟨n, x, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (S.upTo_fg (δ, δ))
  have m (b) := e.le (Submodule.subset_span ⟨b, rfl⟩)
  obtain ⟨Q, sample, null, k⟩ := S.exists_solutions (v := ![(δ, δ), v + (δ, δ)]) !![z, -1] (x := fun b => ![x b, z • x b]) (fun b => Fin.forall_fin_two.2 ⟨m b, h (m b)⟩) (by simp)
  obtain ⟨w, t, same⟩ := exists_sample (Up K) (Q.submatrix (fun _ : Unit => 0) id)
  have rel (j) : z * Q 0 j = Q 1 j := by simpa [mul_apply, add_neg_eq_zero, vecMul, dotProduct] using congrFun₂ null 0 j
  have dvd (j) : (∑ i, Q 0 i * emb _ (Up F) (w i ())) * t () j = Q 0 j := by simpa [mul_apply] using congrFun₂ same () j
  refine ⟨_, isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm ?_), .comb (sample 0) (w · ()), by
    simpa only [Finset.mul_sum, ← mul_assoc, rel] using! IsSample.comb (sample 1) (w · ())⟩
  have l := S.even (v := (δ, δ)) le_rfl (y := ∑ i, Q 0 i * emb _ (Up F) (w i ())) fun _ m => (Submodule.span_le (p := (times K _).range)).2 (Set.range_subset_iff.2 fun b =>
    let ⟨y, k⟩ := k b; ⟨∑ j, t () j • y j, by rw [DistribSMul.toLinearMap_apply, Finset.smul_sum]; simpa only [← mul_smul, dvd] using! k 0⟩) (e.ge m)
  rw [S.Rk_upTo, area_diag p.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at l
  exact (le_mul_iff_one_le_left (by positivity)).1 l

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a b : Deg H} {M : Y.Mod H}

theorem Degrees.wide_of (D : Degrees H) (p : 0 ≤ v) {x : Y.flat.Fn} (h : ∀ δ > 0, ∃ q ∈ Y.wideSec (D.deg (δ, δ)), IsUnit q ∧
    (x * q ∈ Y.wideSec (D.deg (v + (δ, δ))) ∨ q * x ∈ Y.wideSec (D.deg (v + (δ, δ))))) : x ∈ Y.wideSec (D.deg v) := by
  obtain ⟨x, rfl⟩ := mk₃_surjective x
  refine (mem_wideSec (D.isConvex p)).2 ⟨x, rfl, nearby_of_fractions (D.isConvex p) fun U u V m ε z => ?_⟩
  obtain ⟨δ, pos, u, m⟩ := (eventually_mem_nhdsWithin.and ((eventually_mem_nearby (Divisors.unit_mem (zero_mem (units P))) (D.isConvex zero_le_one) u).and
    (eventually_mem_nearby (D.isConvex p) (D.isConvex zero_le_one) m))).exists
  rw [← Submodule.coe_smul, ← map_smul, show δ • (1 : ℝ × ℝ) = (δ, δ) by ext <;> simp] at u m
  rw [zero_add] at u; rw [← Submodule.coe_add, ← map_add] at m
  have l : (0 : ℝ × ℝ) ≤ (δ, δ) := ⟨pos.le, pos.le⟩
  obtain ⟨_, mem, ⟨q, rfl⟩, k⟩ := h δ pos
  obtain ⟨⟨σ, e, t⟩, r, inv⟩ := And.intro ((mem_wideSec (D.isConvex l)).1 mem) (mk₃_surjective q⁻¹.1)
  have one := (mk₃_eq_iff (a := σ * r) (b := 1)).1 (by rw [RingHom.map_mul, RingHom.map_one, e, inv, q.mul_inv])
  rcases k with k | k <;> obtain ⟨β, eq, s⟩ := (mem_wideSec (D.isConvex (add_nonneg p l))).1 k <;> [
    replace eq : mk₃ x = mk₃ (β * r) := (by rw [RingHom.map_mul, eq, inv, Units.mul_inv_cancel_right]);
    replace eq : mk₃ x = mk₃ (r * β) := (by rw [RingHom.map_mul, eq, inv, Units.inv_mul_cancel_left])] <;>
      filter_upwards [t.eventually_mem u, s.eventually_mem m, one.eventually_le_const z, (mk₃_eq_iff.1 eq).eventually_le_const z] with i a b c d
  exacts [⟨_, a, _, b, _, c, .inl d⟩, ⟨_, a, _, b, _, c, .inr d⟩]

namespace NearSectionPair
variable {S : Exchange Y.C F} (T : NearSectionPair H S) (L : Flat fun _ => M) {x : AmbientSpace Y.C F}

theorem exists_numerator (h : S.IsSample v z) (C : T.Exact v δ) : ∃ β : I → Y.Ring, (∀ q, β q ∈ Y.all.sec (T.deg (v + (δ, δ)))) ∧ Y.seq C.σ * up T.ι z = Y.seq β := by
  obtain ⟨c, rfl⟩ := h
  choose β m e using fun q => (Y.secs _).sum_mem (t := .univ) fun l _ => (Y.secs _).smul_mem (MulOpposite.op (c q l)) ⟨_, C.num q l, rfl⟩
  refine ⟨β, m, ?_⟩
  rw [up_mk, seq_apply, seq_apply, ← RingHom.map_mul, ← sub_eq_zero, ← RingHom.map_sub]
  refine null_mono C.null fun q => rkOf_le_of_dvd (A := Y.Fn) ?_
  simp only [Pi.sub_apply, Pi.mul_apply, show Y.fn (β q) = _ from e q, comb_eq, map_sum, map_mul, T.const, Finset.mul_sum, ← mul_assoc, Variety.smul_eq, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun l _ => ((C.dvd q l).mul_right _).trans (sub_mul ..).dvd

theorem sample_mem (p : 0 ≤ v) (h : S.IsSample v z) : up T.ι z ∈ Y.wideSec (T.deg v) := T.wide_of p fun δ z => by
  obtain ⟨C⟩ := T.nonempty_exact v z
  obtain ⟨β, m, e⟩ := T.exists_numerator h C
  have l : (0 : ℝ × ℝ) ≤ (δ, δ) := ⟨z.le, z.le⟩
  exact ⟨_, Free.seq_mem C.den (T.isConvex l), C.narrow.2, .inr (e ▸ Free.seq_mem m (T.isConvex (add_nonneg p l)))⟩

variable [Serves Y.C F]

theorem poly_mem (p : 0 ≤ v) (h : S.IsPoly v z) : up T.ι z ∈ Y.wideSec (T.deg v) := T.wide_of p fun δ z =>
  have l : (0 : ℝ × ℝ) ≤ (δ, δ) := ⟨z.le, z.le⟩
  let ⟨_, u, a, b⟩ := h.exists_fraction z; ⟨_, T.sample_mem l a, u.map _, .inl (map_mul (up T.ι) .. ▸ T.sample_mem (add_nonneg p l) b)⟩

def Clears : Prop := ∀ ⦃v z⦄, 0 ≤ v → S.IsPoly v (mk₃ z) → T.Clear v fun q (_ : Unit) => T.ι (z q)

variable {T} in
theorem Clears.π_act (c : T.Clears) (e : T.Letter M a) (p : 0 ≤ u) (h : S.IsPoly u z) (o : Lies T.reserved z) (l : v + (u + 1) ≤ w) (m : x ∈ S.O v) :
    e.π L w (z • x) = act L _ _ (up T.ι z) (e.π L v x) := by
  obtain ⟨z, on, rfl⟩ := exists_rep (J := T.spare) Set.subset_union_right o
  obtain ⟨C⟩ := (c p h).nonempty (fun q _ => T.ι.lies_iff.2 (on.apply q)) T.spare one_pos
  have sub : T.reserved ∪ .range T.spare ⊆ T.reserved := Set.union_subset le_rfl Set.subset_union_right
  have eq : Y.seq C.σ * up T.ι (mk₃ z) = Y.seq (C.β · ()) := by
    rw [up_mk, seq_apply, seq_apply, ← RingHom.map_mul, ← sub_eq_zero, ← RingHom.map_sub]
    exact null_mono C.null fun q => rkOf_le_of_dvd (A := Y.Fn) (C.dvd q ())
  have k : u + v + 1 ≤ w := by rwa [add_comm u, add_assoc]
  have le := (le_add_of_nonneg_right zero_le_one).trans k
  have wide {a w} (l : u + v ≤ w) := wideSec_mono (T.step (a := a) ((add_comm ..).trans_le l)) (T.poly_mem p h)
  obtain ⟨_, same, narrow, -⟩ := C.narrow.exists (a + T.deg w)
  rw [← same] at narrow
  refine (C.narrow.bijective L _).1 ?_
  rw [e.π_one L le (h.mem m), act_act L (one_mem (add_le_add le_rfl (T.mono le))) narrow, act_act L (wide le) narrow, _root_.mul_one, ← seq_apply, eq, Letter.π, Letter.π,
    ← e.f.lim_act L C.den (fun q => (C.lies q).1.mono sub) zero_le_one k, ← e.f.lim_act L (C.num · ()) (fun q => ((C.lies q).2.1.apply _).mono sub) (add_nonneg p zero_le_one) l,
    T.π_act L e.good (T.poly_mem p h) (add_comm ..).le m (h.mem m), act_act L (wide le_rfl) (T.wide C.den zero_le_one k), eq]

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
