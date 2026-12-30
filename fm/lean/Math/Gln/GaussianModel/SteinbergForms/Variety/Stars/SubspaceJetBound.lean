import Gln.GaussianModel.SteinbergForms.Variety.Stars.ThinCellJets
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
noncomputable section
namespace SteinbergForms.Stars
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Fintype ι] {T T' : Frame Ω G P} {L : ι → Frame Ω G P}
  {α φ : ι → Cell G} {β : Cell G} {Y : Ω.Sub Unit} {a b w p : Width} {c : ℝ}

theorem le_of_forall_near {a : ℝ} {f : ℝ → ℝ} (h : ∀ ε > 0, a ≤ f ε) (k : ContinuousAt f 0) : a ≤ f 0 :=
  ge_of_tendsto (k.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) (eventually_nhdsWithin_of_forall h)

theorem mul_excess_finsetInf_le {Z : Set Site} {N : Ω.Sub Unit} {M K : κ → Ω.Sub Unit} (n : On Z N) (k : ∀ j, On Z (K j)) (y : On Zᶜ Y)
    (m : ∀ j, On Zᶜ (M j)) (h : ∀ j, exc N (K j) = c) (r : Finset κ) : c * exc Y (r.inf M) ≤ exc (N ⊓ Y) (r.inf fun j => K j ⊔ M j) := by
  induction r using Finset.cons_induction generalizing Y with
  | empty => simp [excess_eq_zero₂.2]
  | cons j r u i =>
    rw [inf_cons, inf_cons, excess_inf_eq_add₂, excess_inf_eq_add₂, excess_inf_sup_of_on_compl₂ n (k j) y (m j), h, mul_add]
    exact add_le_add le_rfl ((i (Class.inf _ y (m j))).trans (excess_mono₃ (by order) le_rfl))

variable [Complete Ω]

@[simp] theorem spaces_option : spaces (Option.elim · T L) = T.space ⊓ spaces L := by simp [spaces, Finset.inf_univ_eq_iInf, iInf_option]

@[simp] theorem kernels_option (y) : kernels (Option.elim · T L) (Option.elim · β α) y = T.K y β ⊔ kernels L α y := by
  simp [kernels, Finset.sup_univ_eq_iSup, iSup_option]

variable {S : Variety Ω G P} (s : S.IsStar T L α)
include s

theorem pairwise_option : Pairwise fun i j : Option ι => Disjoint (i.elim T L).sites (j.elim T L).sites := by
  rintro (_ | i) (_ | j) n
  exacts [(n rfl).elim, s.root j, (s.root i).symm, s.leaves (by simpa using n)]

theorem excess_starRelations_le (ha : T.width + ∑ i, ((L i).width - S.bound • (α i).peak) = a) (hb : T.width + ∑ i, ((L i).width + S.bound • (α i).peak) = b)
    (l : Y ≤ spaces L) (o : On T.sitesᶜ Y) (h : ∀ y, exc Y (kernels L α y) ≤ c) :
    exc (T.space ⊓ Y) (starRelations T L α) ≤ T.unit * (G.vol b * c + (G.vol b - G.vol a) * jets L α) := by
  have z : 0 ≤ c := (exc_nonneg ..).trans (h S.nonempty.some)
  have u := T.unit_pos
  refine (le_of_forall_near (f := fun ε => T.unit * (G.vol b + ε) * c + (T.unit * (G.vol b - G.vol a) * jets L α + ε)) (fun ε e => ?_)
    (by fun_prop)).trans_eq (by ring)
  obtain ⟨κ, _, y, γ, -, ar, -, k⟩ := exists_thin_list s univ_mem e ha hb
  refine (excess_le_add_inf₂ ..).trans (add_le_add ?_ (le_trans (by gcongr) k))
  have := exc_inf_finsetInf_le univ (T.space ⊓ Y) (fun _ => ⊤) fun j => T.K (y j) (γ j) ⊔ kernels L α (y j)
  simp only [inf_top, inf_top_eq] at this
  refine this.trans (le_trans (b := T.unit * (∑ j, (γ j).area) * c) ?_ (by gcongr))
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) o (on_kernels s.root ..)]
  exact mul_le_mul (T.excess_space_le₂ ..) (h _) (exc_nonneg ..) (mul_nonneg u.le (γ j).area_nonneg)

theorem le_excess_star_subspace (ha : T.width + ∑ i, ((L i).width - S.bound • (α i).peak) = a) (f : S.Fits T' β) (d : Disjoint T'.sites T.sites)
    (d' : ∀ i, Disjoint T'.sites (L i).sites) (o : On T'.sitesᶜ Y) {R : Ω.Sub Unit}
    (h : ∀ᶠ γ in G.thin, ∀ y, R ≤ T'.K y β ⊔ (T.K y γ ⊔ kernels L α y)) :
    T'.unit * β.area * (T.unit * G.vol a * jets L α - exc (T.space ⊓ spaces L) Y) ≤ exc (T'.space ⊓ Y) R := by
  have z := mul_nonneg T'.unit_pos.le β.area_nonneg
  refine (le_of_forall_near (f := fun ε => exc (T'.space ⊓ Y) R + T'.unit * β.area * ε) (fun ε e => ?_) (by fun_prop)).trans_eq (by ring)
  obtain ⟨κ, _, y, γ, m, -, k, -⟩ := exists_thin_list s h e ha rfl
  have h₁ := (mul_excess_finsetInf_le (M := fun j => T.K (y j) (γ j) ⊔ kernels L α (y j)) T'.on_space (fun j => T'.on_K (y j) β) o
    (fun j => Class.sup _ (On.compl (T.on_K ..) d) (on_kernels d' ..)) (fun j => S.exc_K f _) univ).trans
      (excess_mono₃ le_rfl (Finset.le_inf fun j _ => m j (y j)))
  have h₂ := mul_le_mul_of_nonneg_left (k.trans (excess_triangle₄ _ Y _)) z
  linarith

theorem transfer (hw : T.width + ∑ i, (L i).width = w) (hp : S.bound • (β.peak + ∑ i, (α i).peak) = p) (pw : p ≤ w) (f : S.Fits T β) (z : β ≠ 0)
    (sm : β.star.supp ⊆ S.nhd) (le : ∀ i, φ i ≤ α i) (g : ∀ i, InGraphs (α i) β.star (φ i)) (l : Y ≤ T.space ⊓ spaces L)
    (h : ∀ y, exc Y (T.K y β ⊔ kernels L α y) ≤ c) :
    β.area * (T.unit * G.vol (w - p) * jets L φ - exc (T.space ⊓ spaces L) Y) ≤
      G.vol (w + 2 * p) * c + (G.vol (w + 2 * p) - G.vol w) * (T.unit * β.area * jets L α) := by
  have b0 := S.bound_pos
  have z₁ := (Cell.peak_pos.2 z).smul b0
  have z₂ : 0 ≤ S.bound • ∑ i, (α i).peak := smul_nonneg b0.le (sum_nonneg fun i _ => (α i).peak_nonneg)
  have z₃ : S.bound • ∑ i, (φ i).peak ≤ S.bound • ∑ i, (α i).peak := by gcongr; exact le _
  rw [smul_add] at hp
  obtain ⟨Z, cz, o, -⟩ := Sys.exists_sites Y Y
  obtain ⟨T', m, wd, d⟩ := S.exists_frame_off (cz.union (T.countable.union (Set.countable_iUnion fun i => (L i).countable))) (hp ▸ z₁.add z₂)
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  replace o := On.compl o d.1
  have s₁ : S.IsStar T' (Option.elim · T L) (Option.elim · β α) :=
    ⟨m, by simp [hp, wd], (Option.rec f s.fits ·), (Option.rec d.2.1 d.2.2 ·), pairwise_option s⟩
  have s₂ : S.IsStar T L φ := ⟨s.mem, z₃.trans s.wide, fun i => (s.fits i).mono (le i), s.root, s.leaves⟩
  have up := excess_starRelations_le s₁ (a := w) (b := w + 2 * p) (c := c) (by simp [← smul_sum, wd, ← hp, ← hw]) (by simp [sum_add_distrib, ← smul_sum, wd, ← hp, ← hw]; ring)
    (by simpa using l) o fun y => by simpa using h y
  rw [show jets (Option.elim · T L) (Option.elim · β α) = T.unit * β.area * jets L α from Fintype.prod_option _] at up
  refine le_of_mul_le_mul_left (le_trans ?_ up) T'.unit_pos
  rw [← mul_assoc, ← β.area_star]
  refine le_of_tendsto (((β.star.tendsto_area_lower.const_mul _).mul_const _).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun δ e => ?_)
  have i := β.star.inside_lower e
  refine le_trans ?_ (le_excess_star_subspace s₂ rfl (Frames.Fits.lower ⟨m, sm, by rw [β.peak_star, wd, ← hp]; exact le_add_of_nonneg_right z₂⟩ δ) d.2.1 d.2.2 o ?_)
  · have := jets_nonneg L φ; have := T.unit_pos; have := T'.unit_pos; have := (β.star.lower δ).area_nonneg
    gcongr _ * (_ * ?_ * _ - _)
    refine G.vol_mono (sub_nonneg.2 pw) ?_
    rw [sum_sub_distrib, ← smul_sum, ← add_sub_assoc, hw, ← hp]; exact sub_le_sub_left (le_add_of_nonneg_of_le z₁.le z₃) _
  filter_upwards [i.inGraphs] with γ k y
  simpa using starRelations_le (T := T') (L := (Option.elim · T L)) (α := (Option.elim · β α))
    (φ := (Option.elim · γ φ)) (Option.rec (inGraphs_star.1 k) (fun j => (g j).mono le_rfl i.le le_rfl) ·) y

end SteinbergForms.Stars
