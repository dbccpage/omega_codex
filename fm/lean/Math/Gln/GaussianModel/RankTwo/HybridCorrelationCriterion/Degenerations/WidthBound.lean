import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Lemmas

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset Topology
variable {A₀ A : Multi} {n : ℕ} {u : ℕ → ℕ} {J : Type} {L : Ideals A₀ u n J} {f : A₀.Hom A} {R : Set Site}

namespace Ideals
variable {C X : (MultiSurfaceFunctions n A.k).Sub Unit} {G : J → (MultiSurfaceFunctions n A.k).Sub Unit} (L f) (i : ℕ)
local notation "b" => MultiSurfaceFunctions.map n f.emb

theorem inf_sup (c : On L.sitesᶜ C) (j) : C ⊓ b (L.source j i) ⊔ b (L.kernel i) = C ⊓ b (L.whole i) ⊔ b (L.kernel i) := by
  have e {Z} (z : On L.sites Z) : C ⊓ b Z ⊔ b (L.kernel i) = C ⊓ b (Z ⊔ L.kernel i) ⊔ b (L.kernel i) := by
    rw [Hom.map_sup, (On.indep_compl (SitedFieldEmbedding.on _ z) c).symm.inf_sup (On.indep_compl (SitedFieldEmbedding.on _ (L.on i).1) c).symm, sup_assoc, sup_of_le_right (inf_le_right (a := C))]
  rw [e ((L.on i).2.2 j), e (L.on i).2.1, le_antisymm (sup_le_sup_right (L.le j i) _) (sup_le (L.generate j i) le_sup_right)]

theorem graded_sup (g : ∀ j, On L.sitesᶜ (G j)) (s : Finset J) : (s.sup fun j => G j ⊓ b (L.source j i)) ⊔ b (L.kernel i) = s.sup G ⊓ b (L.whole i) ⊔ b (L.kernel i) := by
  have d {C : (MultiSurfaceFunctions n A.k).Sub Unit} (c : On L.sitesᶜ C) := (On.indep_compl (SitedFieldEmbedding.on b (L.on i).2.1) c).symm
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ h => rw [sup_cons, sup_cons, sup_sup_distrib_right, h, L.inf_sup f i (g j), (d (g j)).sup_inf (d (Class.finsetSup _ fun j _ => g j)), ← sup_sup_distrib_right]

theorem excess_graded₃ (g : ∀ j, On L.sitesᶜ (G j)) (x : On L.sitesᶜ X) (s : Finset J) :
    exc (s.sup fun j => G j ⊓ b (L.source j i)) (X ⊔ b (L.kernel i)) = exc (L.whole i) (L.kernel i) * exc (s.sup G) X := by
  rw [← Emb.excess_hom_eq (SitedFieldEmbedding.toEmb b), ← excess_inf_sup_of_on_compl₂ (SitedFieldEmbedding.on _ (L.on i).2.1) (SitedFieldEmbedding.on _ (L.on i).1) (Class.finsetSup _ fun j _ => g j) x, exc, sup_comm X, ← sup_assoc,
    L.graded_sup f i g, sup_assoc, inf_comm]; rfl

theorem generates {N} (c : On L.sitesᶜ C) (x : On L.sitesᶜ X) (l : N ≤ b (L.whole i)) (j) :
    N ⊓ (X ⊔ b (L.kernel i) ⊔ C ⊓ b (L.source j i)) = N ⊓ (X ⊔ C ⊔ b (L.kernel i)) := by
  have o := SitedFieldEmbedding.on b (Class.sup _ (L.on i).2.1 (L.on i).1)
  have d {C : (MultiSurfaceFunctions n A.k).Sub Unit} (c : On L.sitesᶜ C) {Z : (MultiSurfaceFunctions n A.k).Sub Unit} (z : On L.sites Z) := (On.indep_compl z c).symm
  rw [Hom.map_sup] at o
  refine le_antisymm (inf_le_inf_left _ (by order)) (le_inf inf_le_left ((inf_le_inf_right _ (l.trans (le_sup_left («b» := b (L.kernel i))))).trans ?_))
  rw [inf_comm, sup_comm (X ⊔ C), sup_inf_assoc_of_le _ le_sup_right, (d x o).sup_inf (d c o), (d c (SitedFieldEmbedding.on _ (L.on i).2.1)).inf_sup (d c (SitedFieldEmbedding.on _ (L.on i).1)),
    sup_right_comm X, sup_assoc X, L.inf_sup f i c]
  exact sup_le (by order) (sup_le_sup inf_le_left (sup_le_sup_left inf_le_right _))

end Ideals

namespace Sheaf
variable (X : Sheaf n A.k J)

@[simps] def add (s : Finset J) : Sheaf n A.k J := ⟨X.graded, fun i => X.sub i ⊔ MultiSurfaceFunctions.const n _ (s.sup (X.graded i))⟩

@[simp] theorem add_empty : X.add ∅ = X := by simp [add]

theorem add_add [DecidableEq J] (s t) : (X.add s).add t = X.add (s ∪ t) := by simp only [add, sup_union, Hom.map_sup, sup_assoc]

variable [Fintype J] {W : Maass.Partition A₀.k J}

theorem tendsto_of_mem {x : ℕ → ℝ} {a c} (h : ∀ i, x i ∈ Set.Icc a c) : Tendsto x (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) x)) :=
  tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map x) (le_principal_iff.2 (mem_map.2 (univ_mem' h)))).imp fun _ h => h.2)

theorem tendsto_corank : Tendsto (fun i => exc (MultiSurfaceFunctions.const n _ (univ.sup (X.graded i))) (X.sub i)) (hyperfilter ℕ) (𝓝 X.corank) :=
  tendsto_of_mem fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_card _)⟩

theorem corank_nonneg : 0 ≤ X.corank := ge_of_tendsto' X.tendsto_corank fun _ => exc_nonneg ..

variable (L f) in
structure Weak : Prop where
  rational : 0 < X.corank → (A.scaled u n).Rational (X.twisted L f)
  graded (i j) : On L.sitesᶜ (X.graded i j)
  sub (i) : On L.sitesᶜ (X.sub i)

theorem tendsto_excess₂ (s) : Tendsto (fun i => exc (MultiSurfaceFunctions.const n _ (Finset.sup s (X.graded i))) (X.sub i)) (hyperfilter ℕ) (𝓝 (X.corank - (X.add s).corank)) := by
  refine (X.tendsto_corank.sub (X.add s).tendsto_corank).congr fun i => ?_
  simp only [exc, add]
  rw [sup_comm (X.sub i), ← sup_assoc, ← Hom.map_sup, sup_of_le_left (sup_mono (subset_univ s))]; ring

theorem corank_add_le (s) : (X.add s).corank ≤ X.corank := sub_nonneg.1 (ge_of_tendsto' (X.tendsto_excess₂ s) fun _ => exc_nonneg ..)

variable {X}

theorem Fits.weak (h : X.Fits L f W R) : X.Weak L f := ⟨fun _ => h.rational, fun i j => On.mono (h.off_graded i j) (by simp), fun i => On.mono (h.off_sub i) (by simp)⟩

theorem rank_twisted {i} (g : ∀ j, On L.sitesᶜ (X.graded i j)) (x : On L.sitesᶜ (X.sub i)) :
    (X.twisted L f i).rank = exc (L.whole i) (L.kernel i) * exc (MultiSurfaceFunctions.const n _ (univ.sup (X.graded i))) (X.sub i) := by
  rw [twisted, Sys.rank_sys, L.excess_graded₃ f i (fun j => SitedFieldEmbedding.on _ (g j)) x, Hom.map_finsetSup]

theorem Weak.step (h : X.Weak L f) (j) : letI 𝓕 := A.scaled u n; letI Y := X.add {j}
    Y.Weak L f ∧ Y.corank • 𝓕.cls (Y.twisted L f) + (X.corank - Y.corank) • 𝓕.cls (fun i => f.sys (L.sys j i)) ≤ X.corank • 𝓕.cls (X.twisted L f) := by
  have o i : On L.sitesᶜ (MultiSurfaceFunctions.const n _ (X.graded i j)) := SitedFieldEmbedding.on _ (h.graded i j)
  have weak r : (X.add {j}).Weak L f := ⟨r, h.graded, fun i => Class.sup _ (h.sub i) (by simpa only [sup_singleton] using o i)⟩
  obtain z | p := X.corank_nonneg.eq_or_lt
  · have z' := (z ▸ X.corank_add_le {j}).antisymm (corank_nonneg _)
    exact ⟨weak (by simp [z']), by simp [← z, z']⟩
  have x := h.rational p
  have cG i : (A.var n).const (MultiSurfaceFunctions.const n _ (X.graded i j)) := A.var_const n ▸ SitedFieldEmbedding.range_self ..
  have cA i : (A.var n).const (MultiSurfaceFunctions.map n f.emb (L.source j i)) := by
    obtain ⟨Z, e⟩ : ∃ Z, MultiSurfaceFunctions.const n _ Z = L.source j i := by simpa [Multi.var_const] using L.const j i
    simp [← e, Multi.var_const]
  have pos : ∀ᶠ i in hyperfilter ℕ, 0 < exc (L.whole i) (L.kernel i) :=
    Eventually.mono x.over fun i m => pos_of_mul_pos_left (rank_twisted (f := f) (h.graded i) (h.sub i) ▸ m.pos) (exc_nonneg ..)
  have c := Eventually.of_forall (f := hyperfilter ℕ) fun i => And.intro (Class.inf _ (cG i) (cA i))
    (le_sup (f := fun j => MultiSurfaceFunctions.const n _ (X.graded i j) ⊓ MultiSurfaceFunctions.map n f.emb (L.source j i)) (mem_univ j))
  have r i := L.excess_graded₃ f i (fun j => SitedFieldEmbedding.on (MultiSurfaceFunctions.const n _) (h.graded i j)) (h.sub i)
  obtain ⟨⟨sub, quot, -⟩, le⟩ := (fun s => And.intro (x.pieces c s) (Varieties.cls_pieces x c s)) <| ((X.tendsto_excess₂ {j}).div X.tendsto_corank p.ne').congr' <|
    pos.mono fun i p => by
      have := r i {j}
      simp only [sup_singleton] at this
      simp only [Pi.div_apply, this, r, sup_singleton, Hom.map_finsetSup, mul_div_mul_left _ _ p.ne']
  have incl (q : 0 < (X.add {j}).corank) := by
    have quot := quot ((div_lt_one p).2 (sub_lt_self _ q))
    have a : (A.scaled u n).Over ((X.add {j}).twisted L f) := by
      filter_upwards [x.over, pos, (tendsto_corank _).eventually_const_lt q] with i m p q
      have ⟨a, b, _⟩ := Sys.over_sys.1 m
      refine Sys.over_sys.2 ⟨a, ?_, ?_⟩
      · rw [add_sub, sup_right_comm, sup_singleton]; exact Class.sup _ b ((A.var n).le (cG i))
      · rw [← Sys.rank_sys]; exact (mul_pos p q).trans_eq (rank_twisted (X := X.add {j}) (h.graded i) (by simpa using Class.sup _ (h.sub i) (o i))).symm
    refine (fun i : (A.scaled u n).Incl _ _ => And.intro (i.rational a quot) (i.cls_le a quot)) (Varieties.incl_of_zero (.of_forall fun i => Sys.incl_sys le_rfl ?_ (by simp)))
    simp only [add_graded, add_sub, sup_singleton, zero_mul, dist_le_zero]
    exact (L.generates f i (o i) (h.sub i) (Finset.sup_le fun j _ => inf_le_of_right_le (Lax.mono _ (L.le j i))) j).symm
  refine ⟨weak fun q => (incl q).1, le_trans ?_ (smul_le_smul_of_nonneg_left le p.le)⟩
  rw [smul_add, smul_smul, smul_smul, mul_sub, mul_div_cancel₀ _ p.ne', mul_one, sub_sub_cancel, add_comm]
  have mono {t : ℝ} {ξ η : (A.scaled u n).Cl} (t0 : 0 ≤ t) (h : 0 < t → ξ ≤ η) : t • ξ ≤ t • η :=
    t0.eq_or_lt.elim (by rintro rfl; simp) fun p => smul_le_smul_of_nonneg_left (h p) t0
  refine add_le_add (mono (sub_nonneg.2 (X.corank_add_le _)) fun q => ?_) (mono (corank_nonneg _) fun q => (incl q).2)
  by_cases a : (A.scaled u n).Rational fun i => f.sys (L.sys j i)
  swap; exact (Varieties.cls_of_not a).trans_le (Varieties.Nef.cls _).nonneg
  refine (Varieties.covers_of_zero ?_).cls_le (sub (div_pos q p)) a
  filter_upwards [a.over, (X.tendsto_excess₂ {j}).eventually_const_lt q] with i a q
  rw [inf_comm, sup_comm, ← sys_mul (SitedFieldEmbedding.on _ ((L.on i).2.2 j)) (SitedFieldEmbedding.on _ (L.on i).1) (o i) (h.sub i), ← SitedFieldEmbedding.sysMap_sys]
  exact Sys.covers_mul (F' := ⊤) (A.var n).rich a (Sys.over_sys.2 ⟨cG i, trivial, by simpa only [sup_singleton] using q⟩)

variable {ℓ : (A.scaled u n).Cl →ₗ[ℝ] ℝ} {v : ℝ} {s : Finset J}

theorem Weak.add (h : X.Weak L f) (m : Monotone ℓ) (l : ∀ j ∈ s, v ≤ ℓ ((A.scaled u n).cls fun i => f.sys (L.sys j i))) : letI Y := X.add s
    Y.Weak L f ∧ Y.corank * (ℓ ((A.scaled u n).cls (Y.twisted L f)) - v) ≤ X.corank * (ℓ ((A.scaled u n).cls (X.twisted L f)) - v) := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | insert j s _ k =>
    obtain ⟨h, k⟩ := k fun j m => l j (mem_insert_of_mem m)
    rw [insert_eq, union_comm, ← add_add]
    have := m (h.step j).2
    simp only [map_add, map_smul, smul_eq_mul] at this
    exact ⟨(h.step j).1, by linarith [mul_le_mul_of_nonneg_left (l j (mem_insert_self ..)) (sub_nonneg.2 ((X.add s).corank_add_le {j}))]⟩

theorem Weak.gain [DecidableEq J] (h : X.Weak L f) (m : Monotone ℓ) (l : ∀ j, v + (if j ∈ s then 1 else 0) ≤ ℓ ((A.scaled u n).cls fun i => f.sys (L.sys j i))) :
    X.corank - (X.add s).corank ≤ X.corank * (ℓ ((A.scaled u n).cls (X.twisted L f)) - v) := by
  obtain ⟨h, a⟩ := h.add m (v := v + 1) (s := s) fun j m => by simpa only [m, ite_true] using l j
  have c := (h.add m (v := v) (s := univ) fun j _ => (le_add_of_nonneg_right (by positivity)).trans (l j)).2
  rw [sub_eq_self.1 (tendsto_nhds_unique ((X.add s).tendsto_excess₂ univ) (tendsto_corank _))] at c
  linarith

theorem Fits.width_le (h : X.Fits L f W R) (y : J → Bool) :
    (limUnder (hyperfilter ℕ) fun i => HardSubspace₂.width ((W.image ((MultiSurfaceFunctions.const n _).comp f.emb).toEmb).map y) (X.sub i)) ≤
      ∑ s, (X.corank - (X.add {j | y j = s}).corank) - X.corank := by
  have t (Z : ℕ → (MultiSurfaceFunctions n A.k).Sub Unit) := tendsto_of_mem fun i => ⟨rk_nonneg (Z i), rk_le_card _⟩
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_limUnder ⟨_, (t _).sub (tendsto_finsetSum _ fun s _ => t _)⟩)
    ((tendsto_finsetSum _ fun s _ => X.tendsto_excess₂ _).sub X.tendsto_corank) fun i => ?_
  have l s : MultiSurfaceFunctions.const n _ (({j | y j = s} : Finset J).sup (X.graded i)) ≤ (W.image ((MultiSurfaceFunctions.const n _).comp f.emb).toEmb).map y s := by
    rw [Partition.map_apply, Hom.map_finsetSup]; exact sup_mono_fun fun j _ => (MultiSurfaceFunctions.const n _).mono (h.le_event i j)
  have := sum_fiberwise univ y fun j => rk (X.graded i j)
  simp only [← Algebraicity₂.Narrow.rk_graded (W := W.image f.emb.toEmb) (h.le_event i)] at this
  simp only [HardSubspace₂.width, excess_eq_rank_sub_rank_inf₂, inf_of_le_right (h.le i), Emb.rk_eq, sum_sub_distrib, this, inf_comm (X.sub i)]
  linarith [sum_le_sum fun s (_ : s ∈ univ) => rk_mono (inf_le_inf_right (X.sub i) (l s))]

end Sheaf
end RankTwoForms.Hybrid
