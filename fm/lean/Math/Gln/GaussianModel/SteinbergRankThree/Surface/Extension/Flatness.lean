import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SubField
open GaussianFoundations.Nullstellensatz (FlatExt Flat MatrixExtension Family FlatTheory)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P J : Type} [MulAction G P] {k N N' : SubField Ω} {R : Set Site}

def FlatOver (k N : SubField Ω) : Prop := ∃ l : k ≤ N, FlatExt (inclusion l)

namespace FlatOver

omit [Complete Ω] in
theorem inclusion_comp (l : k ≤ N) (l' : N ≤ N') : (inclusion l').comp (inclusion l) = inclusion (l.trans l') :=
  SitedFieldEmbedding.ext fun _ _ _ => N'.incl.eq_iff.1 (by simp)

omit [Complete Ω] in
theorem refl (k : SubField Ω) : FlatOver k k := ⟨le_rfl, by convert FlatExt.refl k.lin; exact SitedFieldEmbedding.ext fun _ _ _ => k.incl.eq_iff.1 (by simp)⟩

omit [Complete Ω] in
theorem trans : FlatOver k N → FlatOver N N' → FlatOver k N' := fun ⟨l, h⟩ ⟨l', h'⟩ => ⟨_, inclusion_comp l l' ▸ h.trans h'⟩

theorem iSup {N : ℕ → SubField Ω} (m : Monotone N) (h : ∀ n, FlatOver k (N n)) : FlatOver k (⨆ n, N n) := by
  classical
  choose l h using h
  have e {M} (l : k ≤ M) : M.incl.comp (inclusion l) = k.incl := SitedFieldEmbedding.ext (by simp)
  let B : Family (fun d => {X : Ω.Sub (Fin d) // ∃ n, N n X}) Ω := fun _ X => X
  refine ⟨(l 0).trans (le_iSup N 0), FlatTheory.generated (incl _) (B := B) ?_ fun d X => sup_right (SubField.mono (iSup_le fun n ι _ X x => ?_) (incl_mem _ X))⟩
  · rw [e]
    refine .of_mem fun T c o => ?_
    let C (n) : Family _ Ω := Family.image (N n).incl fun d a => (N n).toLin (if N n (B d a) then B d a else ⊤)
    have r (n d a) : C n d a = if N n (B d a) then B d a else ⊤ := by by_cases x : N n (B d a) <;> simp [C, x]
    have t : Tendsto C atTop (𝓝 B) := tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a => a.2.elim fun n x =>
      tendsto_atTop_of_eventually_const (i₀ := n) fun _ l => (r ..).trans (ite_eq_left (m l x))
    refine Nullstellensatz.isClosed_flatTypes.mem_of_tendsto (((Nullstellensatz.continuous_typeOver k.incl).tendsto B).comp t) (.of_forall fun n => ?_)
    exact Flat.mem (B := C n) (e (l n) ▸ (Nullstellensatz.flat_image _).2 ((h n).family _)) c fun d a => by rw [r]; split <;> simp [o]
  · exact (Nullstellensatz.mem_toFin _).1 (B.mem_field _ ⟨_, n, (Nullstellensatz.mem_toFin _).2 x⟩)

theorem of_tendsto {A : J → Ω.Sub Unit} {B : ℕ → J → Ω.Sub Unit} {U : J → Set Site} (r : R.Countable) (c : ∀ g, (U g).Countable)
    (d : ∀ g, Disjoint R (U g)) (a : ∀ g, On (U g) (A g)) (b : ∀ n g, k (B n g) ∧ On (R ∪ U g) (B n g))
    (h : ∀ (m : ℕ) (p : Fin m → Equiv.Perm Site) (g : Fin m → J) (X), (∀ i, ∀ s ∈ R, p i s = s) → k X → On Rᶜ X →
      Tendsto (fun n => rk (pi (fun i => perm (p i) (B n (g i))) ⊓ X)) atTop (𝓝 (rk (pi (fun i => perm (p i) (A (g i))) ⊓ X)))) :
    FlatOver k (k.adjoin A) := by
  choose C e using fun n g => k.exists_incl (b n g).1
  have o (n g) : On (R ∪ U g) (C n g) := k.incl.on_iff.1 (e n g ▸ (b n g).2)
  have := fun g => HasLim.of_on (r.union (c g)) (o · g)
  let j := (MatrixExtension.scalar _).comp (udiag (hyperfilter ℕ) k.lin)
  let A' (g) := MatrixExtension.toMatrixOnSites R (ulim (hyperfilter ℕ) (C · g))
  have a' (g) : On (U g) (A' g) := On.mono (MatrixExtension.on_diff_bury (on_ultralimit (.of_forall (o · g)))) (by simp)
  have s : SameType (j.compPartialFieldEmb k.toLin) A A' := .of_pi fun m p g X x => by
    obtain ⟨X, rfl⟩ := k.exists_incl x
    obtain ⟨V, v, x⟩ := exists_on X
    obtain ⟨q, off⟩ := Site.exists_disjoint (v.union (Set.countable_iUnion fun i => (c (g i)).image (p i))) r
    simp only [Set.image_union, Set.image_iUnion, Set.disjoint_union_right, Set.disjoint_iUnion_right, ← Set.image_comp] at off
    choose p' fix eq using fun i => Site.exists_glue₂ r (c (g i)) 1 (q * p i) (d _) (by simpa using off.2 i)
    have y : On Rᶜ (perm q X) := On.compl (On.image x q) off.1
    have t := (h m p' g _ fix (k.incl_mem _) (k.incl.on y)).mono_left Nat.hyperfilter_le_atTop
    simp only [← e, ← k.incl.map_perm, ← k.incl.map_pi, ← k.incl.map_inf, Emb.rk_eq] at t
    have u := ((MatrixExtension.toMatrixOnSites R).rk_eq _).trans (rk_ultralimit_eq t)
    simp only [ultralimit_inf, ultralimit_pi, ulim_const_eq_ultrapowerDiagonal, Hom.map_inf, Lax.map_pi, MatrixExtension.bury_eq_scalar_of_on_compl ((udiag _ _).on y)] at u
    simp only [ultralimit_perm, MatrixExtension.bury_perm_comm (fix _)] at u
    rw [← (perm q).rk_eq, ← (perm q).rk_eq (_ ⊓ k.incl X)]
    simpa [-Emb.rk_eq, ← perm_mul, ← On.congr (a _) (eq _), ← On.congr (a' _) (eq _), j] using u
  refine ⟨k.le_adjoin A, .of_comp s.extend.toSitedFieldEmbedding ?_⟩
  rw [show s.extend.toSitedFieldEmbedding.comp _ = j from SitedFieldEmbedding.ext fun _ _ X => by simp]
  exact FlatExt.flatExt_scalar_comp (j := udiag (hyperfilter ℕ) k.lin) (.diagonal _)

end FlatOver

theorem Surface.Var.flatOver {S : Surface Ω G P} (v : S.Var) : FlatOver v.const v.field := by
  choose W m w using fun n : ℕ => v.exists_frame (w := n + 1) (by positivity)
  have cancel (n) := v.rich.exists_cancel (le_baseConstantPart v.const.toClass.bot) (v.const_space (m n)) (W n).space_ne_bot.bot_lt (W n).countable (Class.bot _)
    (W n).on_space Set.countable_empty
  choose q k _ using cancel
  let R := ⋃ n, (W n).sites ∪ (q n).new
  have r : R.Countable := Set.countable_iUnion fun n => (W n).countable.union (q n).countable
  have sub (n) : (W n).sites ∪ (q n).new ⊆ R := Set.subset_iUnion_of_subset n le_rfl
  let J := {p : v.Tiny .univ 0 // Disjoint R p.T.sites}
  have e : v.field = v.const.adjoin fun p : J => p.1.T.K v.pt p.1.ψ := by
    refine le_antisymm (v.field_le_of_fits (le_adjoin _ _) univ_mem fun T m ψ f s => ?_) (adjoin_le.2 ⟨v.const_le, fun p => v.field_K p.1.mem _⟩)
    obtain ⟨g, d⟩ := Site.exists_disjoint T.countable r
    exact (perm_iff g).1 (adjoin_self _ (fun p : J => p.1.T.K v.pt p.1.ψ) ⟨⟨_, ψ, v.move_mem m g, f.move g, s, by simp [T.width_pos.le]⟩, d⟩)
  rw [e]
  classical
  refine .of_tendsto (B := fun n p => if S.Fits (W n) p.1.ψ then (q n).down ((W n).D p.1.T p.1.ψ) else ⊤) r (·.1.T.countable) (·.2)
    (fun _ => Frame.on_K ..) (fun n p => ?_) fun l p g X fix c o => ?_
  · split_ifs with f
    · exact ⟨(k n).down (Class.bot _) (v.const_D (m n) p.1.mem (p.2.mono_left (Set.subset_union_left.trans (sub n))) f p.1.fits),
        On.mono ((q n).on_down (Frame.on_D ..)) (by have := sub n; grind)⟩
    · simp
  let T (i) := (g i).1.T.move (p i); let ψ (i) := (g i).1.ψ
  have f (i) : S.Fits (T i) (ψ i) := (g i).1.fits.move _
  have d (i) : Disjoint R (T i).sites := Site.image_of_fix (fix i) ▸ (Set.disjoint_image_iff (p i).injective).2 (g i).2
  obtain ⟨C, h⟩ := S.rk_diagonals_inf fun i => (f i).toWide
  have sub' (n) := Set.union_subset_iff.1 (sub n)
  replace h (n) := h _ (v.subset (m n)) (fun i => (d i).mono_left (sub' n).1) X (On.mono o (Set.compl_subset_compl.2 (sub' n).1))
  have i : ⨅ x, rk (Frame.block T ψ x ⊓ X) = rk (Frame.block T ψ v.pt ⊓ X) := IsLeast.csInf_eq
    ⟨⟨_, rfl⟩, Set.forall_mem_range.2 (v.rk_block_inf_le (fun i => v.move_mem (g i).1.mem _) (fun i => (f i).toWide) c)⟩
  simp only [i, w] at h
  have t := (squeeze_zero (h · |>.1) (h · |>.2) (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_sub
    (rk (Frame.block T ψ v.pt ⊓ X))
  simp only [sub_sub_cancel, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (S.bound * (ψ i).peak)] with n b
  have a (i) : S.Fits (W n) (g i).1.ψ := ⟨v.subset (m n), (f i).small, by linarith [b i, w n]⟩
  have u : (pi fun i => perm (p i) ((q n).down ((W n).D (g i).1.T (g i).1.ψ))) = (q n).down ((W n).diagonals T ψ) := by
    simp only [(q n).perm_down fun s h => fix _ s (sub n h), ← Frame.D_move, (W n).move_eq_self fun s h => fix _ s ((sub' n).1 h)]
    ext; simpa [Cancel.mem_down, Frame.diagonals, mem_pi] using forall_comm
  have le : (W n).diagonals T ψ ≤ (W n).space.pow _ := fun z a => mem_pow.2 fun i => (W n).D_le_left _ _ (mem_pi.1 a i.1)
  have off : On (q n).newᶜ ((W n).diagonals T ψ ⊓ X) := Class.inf _
    (Class.pi _ fun i => On.compl (Frame.on_D ..) ((q n).disjoint.symm.union_right ((d i).mono_left (sub' n).2)))
    (On.mono o (Set.compl_subset_compl.2 (sub' n).2))
  simp [a, u, ← (q n).down_inf_off (On.mono o (Set.compl_subset_compl.2 (sub n))), (q n).rk_down off, inf_eq_left.2 (inf_le_of_left_le le)]

end SteinbergRankThree
