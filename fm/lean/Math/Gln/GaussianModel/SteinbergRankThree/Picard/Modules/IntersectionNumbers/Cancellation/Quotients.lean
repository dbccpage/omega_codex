import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.HomologyRank
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {h : ℕ} {t : ℕ → Fin h → Ω.Map Unit Unit} {N Z : ℕ → Ω.Sub Unit} {R R' : Set Site} {X Y A : Ω.Sub Unit} {ι : Type*}

theorem Exact.cancel (x : Exact t (N · ⊓ Y) (Z · ⊔ A) 0) (o : ∀ a c, On R (t a c).graph) (n : ∀ a, On R (N a)) (z : ∀ a, On R (Z a))
    (y : On Rᶜ Y) (a : On Rᶜ A) (ne : ¬Y ≤ A) : Exact t N Z 0 := by
  have k : On R (koszulMap t).graph := Class.HasMap.matrix fun I J => sum_induction _ _ (fun _ _ => .add) (by simp) fun c m => by
    split; exacts [Class.HasMap.zsmul (o _ c) _, by simp]
  replace n : On R (chains h N) := Class.pi _ fun _ => n _
  replace z : On R (chains h Z) := Class.pi _ fun _ => z _
  have c : On R (chains h N ⊓ (koszulMap t).preimage (chains h Z)) := Class.inf _ n (Class.relPreimage _ k z)
  have b : On R ((koszulMap t).image (chains h N) ⊔ chains h Z) := Class.sup _ (Class.relImage _ k n) z
  have e : chains h (N · ⊓ Y) = chains h N ⊓ Y.pow _ := by ext; simp [chains, forall_and, Unique.forall_iff]
  have e' : chains h (Z · ⊔ A) = chains h Z ⊔ A.pow _ := by rw [chains, pi_sup]; congr 1; ext; simp [Unique.forall_iff]
  have l := excess_eq_zero₂.1 (x.defect_le.antisymm (exc_nonneg ..))
  rw [e, e'] at l
  have := RankTwoForms.excess_inf_sup_pow c b y a
  rw [excess_eq_zero₂.2, zero_eq_mul, excess_eq_zero₂, excess_eq_zero₂, or_iff_left ne] at this
  · refine ⟨⊥, by simp, fun f m k => ?_⟩
    obtain ⟨_, i, w, z, e⟩ := Lin.Sub.mem_sup.1 (this (x := fun p => f p.1 p.2)
      ⟨Lin.Sub.mem_pi.2 m, Lin.Map.mem_preimage.2 (Lin.Sub.mem_pi.2 fun I => (koszulMap_apply ..).symm ▸ k I)⟩)
    obtain ⟨g, m, rfl⟩ := Lin.Map.mem_image.1 i
    refine ⟨fun I i => g (I, i), 0, zero_mem _, fun I => ⟨Lin.Sub.mem_pi.1 m I, ?_⟩⟩
    convert Lin.Sub.mem_pi.1 z I using 1
    ext; simp [← koszulMap_apply, eq_sub_of_add_eq' e]
  · rw [inf_right_comm, sup_assoc]
    exact le_trans (by gcongr; exact le_sup_left) (l.trans (by gcongr; exact inf_le_left))

theorem finsetInf_ne_bot {X : ι → Ω.Sub Unit} {R : ι → Set Site} (d : Pairwise fun i j => Disjoint (R i) (R j)) (o : ∀ i, On (R i) (X i))
    (n : ∀ i, X i ≠ ⊥) (s : Finset ι) : s.inf X ≠ ⊥ := fun e => by
  have := excess_finsetInf (s := s) (Y := fun _ => ⊥) d fun i _ => ⟨o i, Class.bot _⟩
  rw [e, excess_eq_zero₂.2 bot_le] at this
  exact prod_ne_zero_iff.2 (fun i _ e => n i (bot_unique (excess_eq_zero₂.1 e))) this.symm

variable [Complete Ω]

theorem mem_of_inf_mem {F : SubField Ω} (f : F (X ⊓ Y)) (i : Indep X Y) (n : Y ≠ ⊥) : F X := by
  obtain ⟨R, R', c, -, d, x, y⟩ := i.exists_countable
  let V := ⨆ g : fixingSubgroup (Equiv.Perm Site) R, perm g.1 Y
  have fix (g : fixingSubgroup (Equiv.Perm Site) R) : ∀ s ∈ R, g.1 s = s := (mem_fixingSubgroup_iff _).1 g.2
  have o (g : fixingSubgroup (Equiv.Perm Site) R) : On Rᶜ (perm g.1 Y) := by
    simpa only [Equiv.image_compl, Site.image_of_fix (fix g)] using On.image (On.compl y d) g.1
  have k : On R V := (on_iff c).2 fun g m => by
    simpa [V, perm_mul] using (Equiv.mulLeft (⟨g, (mem_fixingSubgroup_iff _).2 m⟩ : fixingSubgroup _ R)).iSup_comp (g := fun g => perm g.1 Y)
  have z : V ≠ ⊥ := ne_bot_of_le_ne_bot n (le_iSup_of_le 1 (by simp))
  have e : ⊤ ≤ V := (inf_pow_le_iff .top_left (On.indep_compl k (on_iSup o)) z).1 (by simp [V])
  rw [← top_inf_eq X, ← top_unique e, iSup_inf_of_indep fun g => (On.indep_compl x (o g)).symm]
  exact F.iSup_mem fun g => by simpa [On.fixed x (fix g), inf_comm] using F.perm_mem g.1 f

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ψ : Profile G}

theorem le_of_inf_le_D {T L : Frame Ω G P} (t : T ∈ S.frames) (m : L ∈ S.frames) (z : ψ ≠ 0) (d : Disjoint L.sites T.sites) (y : On L.sitesᶜ Y)
    (a : On L.sitesᶜ A) (a' : On T.sitesᶜ A) (l : Y ⊓ L.space ≤ L.D T ψ ⊔ A) : Y ≤ A := by
  obtain ⟨g, p⟩ : ∃ g, 0 < ψ g := by contrapose! z; exact Divisor.ext fun g => (z g).antisymm (ψ.nonneg g)
  have n : ψ.lower (ψ g / 2) ≠ 0 := fun e => by have := congr($e g); simp at this; grind
  obtain ⟨α, i, f, z⟩ := ((thin_inGraphs ψ (half_pos p)).and ((S.thin_fits m).and thin_ne_zero)).exists
  rw [← bot_sup_eq A, ← S.iInf_K_eq_bot t n, iInf_sup_of_indep fun _ => On.indep_compl (T.on_K ..) a']
  refine le_iInf fun x => excess_eq_zero₂.1 ?_
  have := excess_inf_sup_of_on_compl₂ L.on_space (L.on_K x α) y (Class.sup _ (On.compl (T.on_K x (ψ.lower (ψ g / 2))) d) a)
  rw [excess_eq_zero₂.2, S.exc_K f] at this
  · exact (zero_eq_mul.1 this).resolve_left (mul_pos L.unit_pos (Divisor.area_pos.2 z)).ne'
  · rw [inf_comm, ← sup_assoc]; exact l.trans (sup_le_sup_right ((L.D_le_box T x i).trans (sup_le_sup inf_le_left inf_le_right)) _)

theorem not_inf_le_D {T L : ι → Frame Ω G P} (t : ∀ i, T i ∈ S.frames) (m : ∀ i, L i ∈ S.frames) (z : ψ ≠ 0) (d : ∀ i j, Disjoint (L i).sites (T j).sites)
    (dT : Pairwise fun i j => Disjoint (T i).sites (T j).sites) (dL : Pairwise fun i j => Disjoint (L i).sites (L j).sites) (y : ∀ i, On (L i).sitesᶜ Y)
    (n : Y ≠ ⊥) (s : Finset ι) : ¬Y ⊓ s.inf (fun i => (L i).space) ≤ s.sup fun i => (L i).D (T i) ψ := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s n k =>
    have e {j} (m : j ∈ s) := (ne_of_mem_of_not_mem m n).symm
    rw [inf_cons, sup_cons, inf_comm (L i).space, ← inf_assoc]
    exact mt (le_of_inf_le_D (t i) (m i) z (d i i) (Class.inf _ (y i) (Class.finsetInf _ fun j m => On.compl (L j).on_space (dL (e m))))
      (Class.finsetSup _ fun j m => On.compl (Frame.on_D ..) ((dL (e m)).union_right (d i j)))
      (Class.finsetSup _ fun j m => On.compl (Frame.on_D ..) ((d j i).symm.union_right (dT (e m))))) k

theorem D_ne_bot {T T' : Frame Ω G P} {s : ℝ} (m : T ∈ S.frames) (m' : T' ∈ S.frames) (d : Disjoint T.sites T'.sites) (p : 0 < s) (l : s ≤ T.width)
    (l' : s ≤ T'.width) (small : tsupport ψ ⊆ S.nhd) (peak : S.bound * ψ.peak ≤ 1) (area : 9 * ψ.area < 1) : T.D T' (s • ψ) ≠ ⊥ := fun e => by
  have w : S.bound * (s • ψ).peak ≤ s := by rw [Divisor.peak_smul, max_eq_left p.le]; nlinarith
  have c := (Divisor.tsupport_smul_subset s ψ).trans small
  have k := S.excess_diagonal_le₅ ⟨m, c, w.trans l⟩ ⟨m', c, w.trans l'⟩ d
  have := T.width_pos; have := T'.width_pos; have := T.unit_pos; have := T'.unit_pos; have := S.bound_pos; have := (s • ψ).peak_nonneg; have := ψ.area_nonneg
  have b : T.width + T'.width + S.bound * (s • ψ).peak ≤ 3 * T.width * T'.width / s := by rw [le_div_iff₀ p]; nlinarith
  grw [e, excess_bot₂, (On.indep T.on_space T'.on_space d).rk_inf, T.rk_space, T'.rk_space, Divisor.area_smul, max_eq_left p.le, b] at k
  field_simp at k; linarith

end SteinbergRankThree.Picard.Modules
