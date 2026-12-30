import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.MatrixInverse

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)

section
variable {R : Type} [OpField R] {e f p q x : R}

theorem idem_eq (i : e * e = e) (j : f * f = f) (a : f * e = e) (b : e * f = e) (l : ‖f‖ ≤ ‖e‖) : e = f := by
  have := rank_add (f := f - e) i (by simp [mul_sub, sub_mul, *]) (by simp [mul_sub, *]) (by simp [sub_mul, *])
  rw [add_sub_cancel] at this
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))).symm

theorem exists_inverse (i : p * p = p) (j : q * q = q) (a : q * x = x) (b : x * p = x) (l : ‖p‖ ≤ ‖x‖) (m : ‖q‖ ≤ ‖x‖) :
    ∃ y, y * x = p ∧ x * y = q ∧ p * y = y := by
  obtain ⟨z, h⟩ := OpField.regular x
  obtain ⟨y, h, c, d⟩ : ∃ y, x * y * x = x ∧ p * y = y ∧ y * q = y := ⟨p * z * q, by grind [mul_assoc], by grind [mul_assoc], by grind [mul_assoc]⟩
  exact ⟨y, idem_eq (by rw [mul_assoc, ← mul_assoc x, h]) i (by rw [← mul_assoc, c]) (by rw [mul_assoc, b]) (by rwa [rank_quasi_mul h]),
    idem_eq (by rw [← mul_assoc, h]) j (by rw [← mul_assoc, a]) (by rw [mul_assoc, d]) (by rwa [rank_mul_quasi h]), c⟩

end

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} {M : Kron k ι} {j : SitedFieldEmbedding k L}
  {P X D : L.Sub Unit} {T Z : Set Site}

theorem exists_avoiding {N : Mod k} (d : Definable (N.naturalOrOffSiteOperators j) D) (o : On Z P) (c : Z.Countable) (z : Disjoint Z T) (t : T ⊆ N.sites)
    (h : ∀ θ : Op k, Lies Zᶜ θ → Keeps (up j θ) (P ⊓ D)) :
    ∃ g : Laurent.Sym, (∀ s ∈ Z, g s = s) ∧ On Tᶜ (perm g D) ∧ P ⊓ D = P ⊓ perm g D := by
  obtain ⟨B, sub, cB, d⟩ := definable_countable d
  have := (cB.mono (Set.sep_subset B (Lies N.sitesᶜ))).to_subtype
  obtain ⟨Z', z', c', l⟩ := (lies_pi.2 fun b : {b ∈ B | Lies N.sitesᶜ b} => b.2.2).exists_countable
  obtain ⟨x, r⟩ := Set.countable_iff_exists_subset_range.1 (cB.preimage (up j).injective)
  obtain ⟨g, f, lx⟩ := Stable.exists_copy (c.union c') (N.countable.mono t) x
  obtain ⟨θ, u, lθ, e⟩ := OpField.swaps g _ x (c.union c') f
  have split b (m : b ∈ B) : (∃ n, up j (x n) = b) ∨ Lies Z' b := by
    obtain ⟨a, -, rfl⟩ | n := sub m
    exacts [.inl ((r m).imp fun _ e => by rw [e]), .inr (l.apply ⟨b, m, n⟩)]
  have conj : img (up j θ) D ≤ perm g D := definable_conj d fun b m => by
    obtain ⟨n, rfl⟩ | l := split b m
    · rw [← map_mul, e, map_mul, map_smul]
    · rw [l.fixed fun s m => f s (.inr m)]; exact (((up j).lies_iff.2 lθ).apart l (by grind)).commute
  have f s (m : s ∈ Z) := f s (.inl m)
  refine ⟨g, f, definable_on (definable_copy (B := {a | Lies Tᶜ a}) d fun b m => ?_) fun _ => id, ?_⟩
  · obtain ⟨n, rfl⟩ | l := split b m
    · rw [← map_smul]; exact (up j).lies_iff.2 ((lx.apply n).mono (by grind))
    · rw [l.fixed (by grind)]; exact l.mono (by grind)
  have same := eq_of_le_of_rk_le (h θ (lθ.mono (by grind))) (by
    rw [Stable.rk_img, Op.ker_eq_bot.2 (Op.isUnit_iff_bijective.1 (u.map (up j))).1]; simp)
  refine eq_of_le_of_rk_le (le_inf inf_le_left (same.ge.trans ((img_mono inf_le_right).trans conj))) ?_
  rw [← (perm g).rk_eq (P ⊓ D), Hom.map_inf, On.fixed o f]

namespace Kron

def Matched (M : Kron k ι) (γ : ℝ) : Prop :=
  ∃ e f x : Op k, e * e = e ∧ f * f = f ∧ Lies M.sitesᶜ e ∧ Lies M.sitesᶜ f ∧ ‖e‖ = M.l / 4 ∧ ‖f‖ = 1 / 4 ∧ x ∈ M.ring ∧
    ‖M.p * e‖ ≤ ‖M.q * f * x * (M.p * e)‖ + γ ∧ ‖M.q * f‖ ≤ ‖M.q * f * x * (M.p * e)‖ + γ

theorem tilt_eq_sub {e f : Op k} (o : On Z X) (s : M.sites ⊆ Z) (le : Lies Zᶜ e) (lf : Lies Zᶜ f) (ne : ‖e‖ = M.l / 4) (nf : ‖f‖ = 1 / 4) :
    M.tilt j X = 4 * (rk (img (up j (M.q * f)) X) - rk (img (up j (M.p * e)) X)) := by
  rw [map_mul, map_mul, rk_img_mul ((up j).lies_iff.2 (Lies.mono M.q_mem.2 s)) ((up j).lies_iff.2 lf) o,
    rk_img_mul ((up j).lies_iff.2 (Lies.mono M.p_mem.2 s)) ((up j).lies_iff.2 le) o, OpHom.rank_map, OpHom.rank_map, ne, nf, tilt]
  ring

theorem _root_.FormsAsCovers.Labels.mul_mem_ring_and_idempotent {M : Mod k} {p e : Op k} (m : p ∈ own M) (i : p * p = p) (l : Lies M.sitesᶜ e) (j : e * e = e) :
    p * e ∈ M.ring ∧ p * e * (p * e) = p * e :=
  ⟨mul_mem m.1 (M.mem_of_lies l), IsIdempotentElem.mul_of_commute (Apart.commute ⟨_, m.2, l⟩) i j⟩

theorem Matched.exists_ring (m : M.Matched 0) (h : M.IsSub j P) (tight : M.tilt j P ≤ 0) : ∃ B : Subring (Op k), M.ring ≤ B ∧
    (∀ u ∈ B, Keeps (up j u) P ∧ Solved M.toMod (.id _) u ∧ Solved M.toMod (up j) u) ∧
    ∀ (R : Set Site) X, R.Countable → (∀ u ∈ B, Lies (M.sites ∪ Rᶜ) u → Keeps (up j u) X) → M.tilt j X ≤ 0 := by
  obtain ⟨e, f, x, ie, jf, le, lf, ne, nf, mx, a, b⟩ := m
  obtain ⟨mp, ip⟩ := mul_mem_ring_and_idempotent M.p_mem M.p_idem le ie
  obtain ⟨mq, iq⟩ := mul_mem_ring_and_idempotent M.q_mem M.q_idem lf jf
  obtain ⟨x, y, mx, qx, xp, yx, xy, py⟩ : ∃ x y, x ∈ M.ring ∧ M.q * f * x = x ∧ x * (M.p * e) = x ∧ y * x = M.p * e ∧ x * y = M.q * f ∧
      M.p * e * y = y := by
    generalize M.p * e = p at *; generalize M.q * f = q at *
    have qx : q * (q * x * p) = q * x * p := by simp only [← mul_assoc, iq]
    have xp : q * x * p * p = q * x * p := by simp only [mul_assoc, ip]
    obtain ⟨y, h⟩ := exists_inverse ip iq qx xp (by linarith) (by linarith)
    exact ⟨_, y, mul_mem (mul_mem mq mx) mp, qx, xp, h⟩
  let B := (stabiliser P).comap (up j).toRingHom ⊓ (solved M.toMod (.id _) ⊓ solved M.toMod (up j))
  have sub : M.ring ≤ B := fun u m => ⟨h.keeps m, Solved.of_mem m, Solved.of_mem m⟩
  have my : y ∈ B := by
    refine ⟨?_, Solved.inverse mx (yx ▸ mp) (xy ▸ mq) (yx ▸ py), Solved.inverse mx (yx ▸ mp) (xy ▸ mq) (yx ▸ py)⟩
    have onto : img (up j x) P = img (up j (M.q * f)) P := by
      refine eq_of_le_of_rk_le (by conv_lhs => rw [← qx, map_mul, img_mul]
                                   exact img_mono (h.keeps mx)) ?_
      rw [tilt_eq_sub h.lies le_rfl le lf ne nf, ← yx, map_mul _ y, img_mul, Stable.rk_img (up j y)] at tight
      linarith [rk_nonneg (img (up j x) P ⊓ (up j y).ker)]
    change img (up j y) P ≤ P
    rw [← py, ← yx, mul_assoc, xy, map_mul, img_mul, ← onto, ← img_mul, ← map_mul, yx]
    exact h.keeps mp
  refine ⟨B, sub, fun _ => id, fun R X c keeps => ?_⟩
  obtain ⟨S, -, cS, o⟩ := on_univ X
  obtain ⟨g, fix, l⟩ := Stable.exists_copy M.countable (c.union cS) (e, f, y)
  simp only [Prod.smul_mk, lies_prod] at l
  have keeps := keeps (g • y) (shared_ring ⟨M.sites, M.countable, B, fun l => sub (M.mem_of_lies l)⟩ fix y my) (l.2.2.mono (by grind))
  have eq : g • x * (M.p * g • e) * g • y = M.q * g • f := by
    simpa only [smul_mul', Lies.fixed M.p_mem.2 fix, Lies.fixed M.q_mem.2 fix] using congr(g • $((congrArg (· * y) xp).trans xy))
  rw [tilt_eq_sub (Z := M.sites ∪ S) ⟨S, Set.subset_union_right, cS, o⟩ Set.subset_union_left
    ((l.1.inter (lies_copy_compl le fix)).mono (by grind)) ((l.2.1.inter (lies_copy_compl lf fix)).mono (by grind))
    (by rwa [rank_smul]) (by rwa [rank_smul]), ← eq, map_mul _ _ (g • y), img_mul, map_mul _ (g • x), img_mul, Stable.rk_img (up j (g • x))]
  have := rk_mono (img_mono (a := up j (M.p * g • e)) keeps)
  linarith [rk_nonneg (img (up j (M.p * g • e)) (img (up j (g • y)) X) ⊓ (up j (g • x)).ker)]

end Kron
end FormsAsCovers.Labels
