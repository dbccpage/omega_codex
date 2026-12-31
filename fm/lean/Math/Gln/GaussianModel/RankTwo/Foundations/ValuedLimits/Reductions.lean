import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultraproduct
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Reductions

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Maass.Reduction.ValuationRanks.Valuations
open Maass.Reduction.Valuation (HasConstants)

variable {L k : Lin} [Tensor L] [Tensor k] {ι κ : Type} [Finite ι] [Finite κ] {l : Filter ℝ} (ϖ : Prevaluation L) (e : IsEnd l)

variable {ϖ} in
theorem Smith.r_inv_le {s} {a : L.Map ι κ} {c} (h : ϖ.Smith s a c) (t) : ϖ.r (-t) c ≤ ϖ.r s a - ϖ.r (min t s) a := by
  have p : (ϖ t • c).comp ((ϖ t)⁻¹ • a.comp (c.comp a)) = c.comp a := by ext1; simp [h.inv]
  have q : ((ϖ t)⁻¹ • a.comp (c.comp a)).comp (ϖ t • c) = a.comp c := by ext1; simp [h.inv]
  have := pol_add_inv (p ▸ h.source) (q ▸ h.target) (fun u => (congrArg _ congr($p u)).trans (by simp [smul_def, h.inv]))
    fun u => (congrArg _ congr($q u)).trans (by simp [smul_def, h.inv])
  rw [p, h.rk_source, ← r, h.r_low, ← ϖ.r_at_zero, ϖ.r_smul, zero_sub] at this; linarith

include e in
theorem tendsto_r_end (a : L.Map ι κ) : Tendsto (ϖ.r · a) l (𝓝 (limUnder l (ϖ.r · a))) :=
  e.tendsto (ϖ.monotone_r a) fun s => ⟨ϖ.r_nonneg s a, ϖ.r_le_rk s a⟩

include e in
theorem tendsto_r_neg {a : L.Map ι κ} (h : pol ϖ.val a ≤ 0) : Tendsto (fun η => ϖ.r (-η) a) l (𝓝 0) :=
  tendsto_nhds_of_eventually_eq (e.pos.mono fun _ p => ϖ.r_of_nonpos h (by linarith))

def category : Category L := have := e.neBot
  { Has a := Tendsto (fun η => ϖ.r (-η) a) l (𝓝 0)
    rank a := limUnder l (ϖ.r · a)
    ofMat m := ϖ.tendsto_r_neg e (pol_ofMat m).le
    add h h' := squeeze_zero (fun _ => ϖ.r_nonneg ..) (fun _ => ϖ.r_add ..) (by simpa using h.add h')
    comp h h' := squeeze_zero (fun _ => ϖ.r_nonneg ..) (fun η => le_of_eq_of_le (by congr 1; ring) (ϖ.r_comp ..))
      ((add_zero (0 : ℝ) ▸ h.add h').comp (e.mul one_half_pos))
    copy := by simp
    nonneg a := ge_of_tendsto' (ϖ.tendsto_r_end e a) fun _ => ϖ.r_nonneg ..
    rank_add a b := le_of_tendsto_of_tendsto' (ϖ.tendsto_r_end e _) ((ϖ.tendsto_r_end e a).add (ϖ.tendsto_r_end e b)) fun _ => ϖ.r_add ..
    rank_left h := (le_of_tendsto_of_tendsto' (ϖ.tendsto_r_end e _) (h.add ((ϖ.tendsto_r_end e _).comp (e.mul two_pos)))
      fun _ => le_of_eq_of_le (by congr 1; ring) (ϖ.r_comp ..)).trans_eq (zero_add _)
    rank_right h := (le_of_tendsto_of_tendsto' (ϖ.tendsto_r_end e _) (((ϖ.tendsto_r_end e _).comp (e.mul two_pos)).add h)
      fun _ => le_of_eq_of_le (by congr 1; ring) (ϖ.r_comp ..)).trans_eq (add_zero _)
    rank_copy := by simp
    rank_proj {ι _ p} _ i := tendsto_nhds_unique (ϖ.tendsto_r_end e p) <| tendsto_nhds_of_eventually_eq <| e.pos.mono fun η z => by
      have := ϖ.r_add η p (1 - p); rw [add_sub_cancel, ϖ.r_one z] at this
      linarith [ϖ.r_le_rk η p, ϖ.r_le_rk η (1 - p), p.rk_ker_add_range, rk_mono (show (1 - p).range ≤ p.ker by simp [SetLike.le_def, i])] }

variable (l) in
structure Reduces (x : Galois.Point L k) : Prop where
  integral {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} : Tendsto (fun η => ϖ.r (-η) a) l (𝓝 0) → pol x.toSpec a ≤ 0
  tendsto {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A : L.Sub ι) : Tendsto (ϖ.count · f A) l (𝓝 (rk ((x A).map f)))

variable [Complete L]

theorem splits : ((uprod (hyperfilter ℕ) fun _ => ϖ).category e).Splits ⊤ where
  proj {_ _ A} _ := have h := isProj (uprod (hyperfilter ℕ) fun _ => ϖ) A; ⟨_, trivial, tendsto_r_neg _ e h.pol, h.mem, fun _ => h.fix⟩
  split {ι κ _ _ a} _ _ := by
    have := e.neBot
    obtain ⟨a, _, -, rfl⟩ := exists_ultralimitMap (φ := a) (fun _ => ϖ.constants.rich.hasPackingsAndSwaps_of_le_of_le le_top fun _ _ X _ => ϖ.constants.old X) (by simp)
    have terms {ι κ : Type} [Finite ι] [Finite κ] (a : ℕ → L.Map ι κ) := tendsto_r_uprod (hyperfilter ℕ) a fun _ => ϖ
    generalize (uprod (hyperfilter ℕ) fun _ => ϖ) = D at terms ⊢
    obtain ⟨R, t⟩ : ∃ R, Tendsto (D.r · (ultralimitMap _ a)) l (𝓝 R) := ⟨_, D.tendsto_r_end e _⟩
    obtain ⟨s, slow⟩ : ∃ s : ℕ → ℝ, Tendsto (fun n => ϖ.r (s n) (a n)) (hyperfilter ℕ) (𝓝 R) := by
      simp only [Metric.tendsto_nhds]
      refine exists_diagonal_pos (A := fun _ => ℝ) (p := fun ε n s => dist (ϖ.r s (a n)) R < ε) (fun ε p => ?_) fun _ l h => h.trans_le l
      obtain ⟨η, k⟩ := (Metric.tendsto_nhds.1 t ε p).exists
      exact (((terms a η).dist tendsto_const_nhds).eventually_lt_const k).mono fun _ h => ⟨η, h⟩
    choose c k using fun n => ϖ.exists_smith (a n) (s n)
    have low (η) : Tendsto (fun n => ϖ.r (min η (s n)) (a n)) (hyperfilter ℕ) (𝓝 (min (D.r η (ultralimitMap _ a)) R)) :=
      ((terms a η).min slow).congr fun n => (ϖ.monotone_r _).map_min.symm
    have lim := t.min (tendsto_const_nhds (x := R))
    refine ⟨ultralimitMap _ c, trivial, squeeze_zero (fun _ => D.r_nonneg ..) (fun η => le_of_tendsto_of_tendsto' (terms ..)
      (slow.sub (low η)) fun n => (k n).r_inv_le _) (by simpa using lim.const_sub R), fun w => ?_, ?_⟩
    · simpa using congrArg (ultralimitMap _ · w) (show (fun n => (c n).comp ((a n).comp (c n))) = c from funext fun n => Lin.Map.ext (k n).inv)
    have sub (a b : ℕ → L.Map ι κ) : ultralimitMap (hyperfilter ℕ) (fun n => a n - b n) = ultralimitMap _ a - ultralimitMap _ b := by
      have e {K : Lin} (a b : K.Map ι κ) : a - b = (Lin.Map.ofMat (.fst - .snd)).comp ((a.prod b).comp (.ofMat (.pair 1 1))) := by ext; simp
      have : ultralimitMap (hyperfilter ℕ) (fun n => (a n).prod (b n)) = (ultralimitMap _ a).prod (ultralimitMap _ b) :=
        Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp [Lin.Map.graph_prod])
      simp [e, this]
    refine le_of_tendsto_of_tendsto' (D.tendsto_r_end e _) (by simpa using t.sub lim) fun η => ?_
    rw [← ultralimitMap_comp, ← ultralimitMap_comp, ← sub]
    exact le_of_tendsto_of_tendsto' (terms ..) ((terms ..).sub (low η)) fun n => by simp [← (k n).r_high, Lin.Map.comp_sub]

variable {ϖ} in
omit [Complete L] in
theorem IsProj.range_value {x : Spec L k} {A : L.Sub ι} {p p'} (h : ϖ.IsProj A p) (v : HasValue x p p') : p'.range = x A :=
  (x.eq_of_ge (by simpa [h.range] using x.image_le v ⊤) (by rw [v.rk_eq fun _ => h.fix (h.mem _), h.range])).symm

include e in
theorem exists_reduces : ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (_ : IsRich k) (x : Galois.Point L k),
    Reduction.Onto x ∧ HasConstants x ϖ.const ∧ ϖ.Reduces l x := by
  obtain ⟨k, _, x, h⟩ : ∃ (k : Lin) (_ : Tensor k) (x : Galois.Point L k), ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ},
      Tendsto (fun η => ϖ.r (-η) a) l (𝓝 0) → ∃ a', HasValue x.toSpec a a' ∧ rk a'.range = limUnder l (ϖ.r · a) := by
    obtain ⟨V⟩ := ((uprod (hyperfilter ℕ) fun _ => ϖ).category e).nonempty_vectors
    have s := ϖ.splits e
    refine ⟨V.lin s, inferInstance, ⟨⟨(V.point s).toLax.comp (udiag _ L).toLax, by simp⟩, by simp⟩, fun {_ _ _ _ a} h => ?_⟩
    have r (s) := tendsto_const_nhds_iff.1 (tendsto_r_uprod (hyperfilter ℕ) (fun _ => a) (fun _ => ϖ) s)
    simp only [r, ultralimitMap_const] at h ⊢
    exact (V.exists_hasValue s h).imp fun _ h => ⟨by rw [HasValue, Lax.comp_apply, Hom.map_graph]; exact h.1, h.2⟩
  replace h : ϖ.Reduces l x := ⟨fun t => (h t).choose_spec.1.pol_eq.le, fun f A => by
    obtain ⟨p, v, -⟩ := h (ϖ.tendsto_r_neg e (ϖ.isProj A).pol)
    obtain ⟨_, w, r⟩ := h (ϖ.tendsto_r_neg e ((pol_mat_comp f _).trans (ϖ.isProj A).pol))
    obtain rfl := w.unique (v.mat_comp f)
    simpa [count_eq, rOn, ← r, (ϖ.isProj A).range_value v] using ϖ.tendsto_r_end e ((Lin.Map.ofMat f).comp (ϖ.proj A))⟩
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := Galois.exists_complete k
  have := e.neBot
  have c : HasConstants (F := L) ⟨⟨j.toLax.comp x.toLax, by simp⟩, by simp⟩ ϖ.const := ⟨ϖ.constants.rich, ϖ.constants.old, fun _ _ X Y a b => by
    have := ge_of_tendsto (h.tendsto (.fst + .snd) (X.prod Y)) (e.pos.mono fun s p => (ϖ.rk_le_rOn _ (.ofMat _) p).trans (ϖ.count_eq ..).ge)
    exact (ϖ.constants.rk_sup a b).trans (by simpa [← Lin.Sub.sup_eq_map, -Hom.map_sup, ← j.map_sup] using this)⟩
  obtain ⟨k', _, _, _, y, i, o, c, q⟩ := c.exists_onto
  refine ⟨k', _, ‹_›, ‹_›, y, o, c, fun t => le_of_eq_of_le ?_ (h.integral t), fun f A => ?_⟩
  · rw [pol, poles, ← i.rk_eq, Hom.map_comap, q, Lax.comp_apply, ← Hom.map_comap, j.rk_eq]; rfl
  · rw [← i.rk_eq, Hom.map_map, q, Lax.comp_apply, ← Hom.map_map, j.rk_eq]; exact h.tendsto f A

end RankTwoForms.Prevaluation
