import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.SiuInequality
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.OreFieldOfFractions
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Inclusions

namespace GaussianTensorProducts.Product.Transfer
open GaussianFoundations.Laurent Filter Topology Grand Grand.Volume Grand.Toric FormsAsCovers.Graph.JointVariety
open Grand.Variety (Consts Serves)
open FormsAsCovers.Powers (Frac)
open scoped Pointwise Grand.Volume

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {𝒰 : Ultrafilter I} [GaussianFoundations.Unbounded (𝒰 : Filter I)] [Serves K F]
  {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {m : ℕ} {Y : Numbers E m}

theorem siuInequalityTransfer_of_counts (c : Counts 𝓜 Y) : SiuInequalityTransfer Y Y (.id E) := fun ε e => by
  refine (Volume.exists_move (K := K) (F := F) (𝒰 := 𝒰) e).imp fun θ ⟨θ0, move⟩ => ⟨θ0, fun x y _ h hA lt => ?_⟩
  have big := (mul_pos_iff_of_pos_left θ0).1 (pos_of_lt_add_right (((h.add hA.le).top_le Y).trans_lt lt))
  obtain ⟨⟨P, P', p, p', le, rfl, rfl⟩, A, a, a0, rfl⟩ := h, hA
  rintro _ ⟨X, x, x0, rfl⟩
  have fac : (0 : ℝ) < m.factorial := by positivity
  have eq (P) : top Y (Chow.of P) = vol Y P * m.factorial := (div_mul_cancel₀ _ fac.ne').symm
  simp only [Chow.map_id, AlgHom.id_apply, ← Chow.of_add p.toric a.toric, ← Chow.of_add p'.toric a.toric, ← Chow.of_add p'.toric x.toric,
    ← Chow.of_add (p.add a).toric x.toric, eq, ← mul_assoc, ← add_mul, mul_lt_mul_iff_left₀ fac, mul_le_mul_iff_left₀ fac] at lt ⊢
  replace big : 0 < vol Y A := div_pos big fac
  obtain ⟨W, w, mw⟩ := c _ (p.add a)
  obtain ⟨V, v, one, -⟩ := c.exists_fills_apt a a0 1
  obtain ⟨N, n, nv, nw⟩ : ∃ N, 𝓜.Fills N (points P') ∧ Apt N V ∧ Apt N W :=
    let ⟨N, n, _⟩ := c _ p'; let ⟨g, h⟩ := Volume.exists_separatedFamilies_smul N (V ⊔ W); ⟨_, n.copy g, separatedFamilies_sup_right.1 h⟩
  obtain ⟨B, κ, i, base, reads⟩ := 𝓒.bases (Set.countable_range ![V, W, N * V ⊔ W, N])
  replace reads (n) := (reads _ (Set.mem_range_self n)).1
  have nb : Apt N B := (reads 3).apart
  have frac : ∀ᶠ k in 𝒰, Frac K ε (N k) ((W * B) k) := by
    refine (move _ N V W B κ _ _ mw (c.hasMult a v) big (one.trans (le_mul_of_one i V)) ((nv.symm.sup nw.symm).sup nb.symm).symm (reads 0) (reads 1) (reads 2) ?_).mono ?_
    · obtain ⟨U, u, mu⟩ := c _ (p'.add a)
      have z := add_pos_of_nonneg_of_pos mw.nonneg big
      have below := points_add p' a ▸ n.1.mul v.1 nv
      have := mul_le_mul_of_nonneg_left (((below.sup (w.1.mono (points_mono (by gcongr)))).sub u.2).le.tail_le z) z.le
      exact (this.trans ((mu _ z).trans_le (min_le_left ..))).trans_lt lt
    rintro k ⟨σ, -, unit, sep, y, small, le⟩
    refine ⟨1, σ, y, by simpa using (nw.symm.mul nb.symm).symm.1 k, small, unit, sep, fun s m => ?_⟩
    obtain ⟨x, i, t, d, e⟩ := Submodule.mem_sup.1 (le (Submodule.subset_span (Finset.mul_mem_mul m (Finset.mem_singleton_self σ))))
    exact ⟨x, by rwa [one_smul], by rwa [← e, add_sub_cancel_left]⟩
  replace w := w.congr (.of_base i base (reads 1).apart) (.of_le (le_mul_of_one i W))
  obtain ⟨C, fill, -, off⟩ := c.exists_fills_apt x x0 (N ⊔ W * B)
  rw [separatedFamilies_sup_left] at off
  have lo := c.hasMult (p'.add x) (points_add p' x ▸ n.mul fill off.1)
  have hi : 𝓒.HasMult (W * B * C) _ := c.hasMult ((p.add a).add x) (points_add (p.add a) x ▸ w.mul fill off.2)
  obtain z | z := lo.nonneg.eq_or_lt
  · simpa [← z] using hi.nonneg
  obtain ⟨B', κ', r₁, r₂, r₃, r₄⟩ := 𝓒.exists_reads [N * C, W * B * C, N, W * B]
  have := le_of_tendsto_of_tendsto (r₁.tendsto z) ((r₂.tendsto z).add_const ε) <| frac.mono fun k h => by
    simpa only [Pi.mul_apply, mul_assoc] using! h.tail_le (C := C k * B' k) ((off.1.symm.mul r₃.apart.symm).symm.1 k) ((off.2.symm.mul r₄.apart.symm).symm.1 k)
  nlinarith [(lo _ z).trans (min_self _), (hi _ z).trans_le (min_le_left ..)]

end GaussianTensorProducts.Product.Transfer
