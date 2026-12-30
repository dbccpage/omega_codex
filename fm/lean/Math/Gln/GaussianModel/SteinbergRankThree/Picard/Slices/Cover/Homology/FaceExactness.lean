import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Homology.CubeComplex

noncomputable section

namespace SteinbergRankThree.Picard.Homology
open GaussianFoundations Finset

variable {L : Lin} {σ τ : Type} [LinearOrder σ] [LinearOrder τ] (f : τ ↪o σ) (H : Finset σ)

def Cx.defect [Ranked L] {α : Type} [Finite α] (X : Cx L α) : ℝ := exc X.cycles X.bounds

def vertex (A : Finset τ) : Finset σ := H ∪ A.image f

def twist (A : Finset τ) : ℤ := ∏ a ∈ A, sign H (f a)

@[simp] theorem twist_twist {G : Type*} [AddCommGroup G] (A) (x : G) : twist f H A • twist f H A • x = x := by
  simp [twist, sign, smul_smul, ← mul_pow, ← prod_mul_distrib]

def Cube.face (K : Cube L σ) : Cube L τ := ⟨fun A => K.top (vertex f H A), fun A => K.bot (vertex f H A), fun A a => K.edge (vertex f H A) (f a)⟩

variable [Fintype σ] [Fintype τ]

def toFace : L.Map (Finset σ × Unit) (Finset τ × Unit) := .tuple fun A => twist f H A • term (vertex f H A)

theorem term_toFace (A) (x : _ → L.M) : term A (toFace f H x) = twist f H A • term (vertex f H A) x := rfl

namespace Cube

variable {f H} {K : Cube L σ}

theorem toFace_D (h : K.Good) (n : ∀ a, f a ∉ H) {x} (z : ∀ A, ∀ c ∈ H, term ((vertex f H A).erase c) x ∈ K.bot ((vertex f H A).erase c)) :
    toFace f H (K.cx.D x) - (K.face f H).cx.D (toFace f H x) ∈ (K.face f H).cx.bot := mem_bot.2 fun A => by
  have d : Disjoint H (A.image f) := by simp [disjoint_right, n]
  simp only [map_sub, term_toFace, cx, term_D, univ_inter]
  rw [sum_congr (show vertex f H A = H ∪ A.image f from rfl) fun _ _ => rfl, sum_union d, sum_image f.injective.injOn, smul_add, add_sub_assoc,
    sub_eq_zero.2, add_zero]
  · exact zsmul_mem (sum_mem fun c m => zsmul_mem (h.bot (mem_union_left _ m) (z A c m)) _) _
  refine smul_sum.trans (sum_congr rfl fun a m => ?_)
  have e : (vertex f H A).erase (f a) = vertex f H (A.erase a) := by simp [vertex, erase_union_distrib, image_erase f.injective, n]
  have s : sign (vertex f H A) (f a) = sign H (f a) * sign A a := by
    rw [sign, vertex, filter_union, card_union_of_disjoint (disjoint_filter_filter d)]
    simp [sign, pow_add, filter_image, card_image_of_injective _ f.injective]
  rw [e, s, twist, ← prod_erase_mul _ _ m, mul_smul, mul_smul, sign_sign, map_zsmul, smul_comm]; rfl

theorem defect_le_of_faces [Ranked L] (h : K.Good) {ε : ℝ} (p : 0 ≤ ε) (b : ∀ H, (∀ a, f a ∉ H) → (K.face f H).cx.defect ≤ ε) :
    K.cx.defect ≤ 2 ^ Fintype.card σ * ε := by
  let J := univ.image f
  let F (s : Finset (Finset σ)) : L.Sub (Finset σ × Unit) := K.cx.top ⊓ .pi fun I => if I \ J ∈ s then ⊤ else K.bot I
  have mem {s x} : x ∈ F s ↔ x ∈ K.cx.top ∧ ∀ I, I \ J ∉ s → term I x ∈ K.bot I :=
    and_congr_right' <| mem_terms.trans <| forall_congr' fun I => by split_ifs with e <;> simp [e]
  suffices ∀ s : Finset (Finset σ), (∀ A ∈ s, ∀ B, A ⊆ B → B ∈ s) → exc (F s ⊓ K.cx.cycles) K.cx.bounds ≤ #s * ε from
    (excess_mono₃ (le_inf (fun x m => mem.2 ⟨m.1, by simp⟩) le_rfl) le_rfl).trans ((this univ (by simp)).trans (by simp))
  intro s up
  induction s using Finset.eraseInduction with | H s ih =>
  obtain rfl | ne := s.eq_empty_or_nonempty
  · exact (excess_eq_zero₂.2 (le_sup_of_le_right fun x m => mem_bot.2 fun I => (mem.1 m.1).2 I (by simp))).trans_le (by simp)
  obtain ⟨H, i, least⟩ := s.exists_minimal ne
  specialize ih H i fun A m B l => mem_erase.2
    ⟨by rintro rfl; exact ne_of_mem_erase m (l.antisymm (least (mem_of_mem_erase m) l)), up A (mem_of_mem_erase m) B l⟩
  rw [← card_erase_add_one i, Nat.cast_succ, add_one_mul]
  by_cases n : ∀ a, f a ∉ H
  swap
  · refine le_add_of_le_of_nonneg ((excess_mono₃ (inf_le_inf_right _ fun x m => ?_) le_rfl).trans ih) p
    exact mem.2 ⟨m.1, fun I k => (mem.1 m).2 I fun o => k (mem_erase.2 ⟨by rintro rfl; simp [J] at n, o⟩)⟩
  let pre (I : Finset σ) : Finset τ := {a | f a ∈ I}
  have vp {I} (e : I \ J = H) : vertex f H (pre I) = I := by ext; simp [← e, vertex, pre, J]; grind
  have pv A : pre (vertex f H A) = A := by ext; simp [pre, vertex, n]
  have vs A : vertex f H A \ J = H := by ext; simp [vertex, J]; grind
  have comm {x} (m : x ∈ F s) := toFace_D h n fun A c k => (mem.1 m).2 _ fun o => by
    rw [erase_sdiff_comm, vs] at o; exact notMem_erase c H (least o (erase_subset ..) k)
  have cyc : F s ⊓ K.cx.cycles ≤ (toFace f H).preimage (K.face f H).cx.cycles := fun x ⟨m, z⟩ => by
    obtain ⟨t, z⟩ := Cx.mem_cycles.1 z
    refine Lin.Map.mem_preimage.2 (Cx.mem_cycles.2 ⟨mem_top.2 fun A => zsmul_mem (mem_top.1 t (vertex f H A)) (twist f H A), ?_⟩)
    have : toFace f H (K.cx.D x) ∈ (K.face f H).cx.bot := mem_bot.2 fun A => zsmul_mem (mem_bot.1 z (vertex f H A)) (twist f H A)
    simpa using sub_mem this (comm m)
  have bnd : (toFace f H).preimage (K.face f H).cx.bounds ⊓ (F s ⊓ K.cx.cycles) ≤ K.cx.D.image K.cx.top ⊔ F (s.erase H) ⊓ K.cx.cycles := by
    rintro x ⟨o, m, z⟩
    obtain ⟨u, t, e⟩ := Cx.mem_bounds.1 (Lin.Map.mem_preimage.1 o)
    obtain ⟨y, k, rfl⟩ : ∃ y ∈ F s, toFace f H y = u := by
      refine ⟨chain fun I => if I \ J = H then twist f H (pre I) • term (pre I) u else 0, mem.2 ⟨mem_top.2 fun I => ?_, fun I k => ?_⟩,
        chain_ext fun A => by simp [term_toFace, vs, pv]⟩
      · rw [term_chain]; split_ifs with e
        exacts [zsmul_mem (by simpa only [face, vp e] using mem_top.1 t (pre I)) _, zero_mem _]
      · simp [(ne_of_mem_of_not_mem i k).symm]
    have t := sub_mem (mem.1 m).1 (h.cx.top k.1)
    refine mem_image_sup.2 ⟨y, k.1, mem.2 ⟨t, fun I o => ?_⟩, Cx.mem_cycles.2 ⟨t, by simpa [h.cx.sq k.1] using (Cx.mem_cycles.1 z).2⟩⟩
    by_cases q : I \ J = H
    · have := sub_mem e (comm k)
      rw [sub_sub_sub_cancel_right, ← map_sub] at this
      simpa only [term_toFace, twist_twist, face, vp q] using zsmul_mem (mem_bot.1 this (pre I)) (twist f H (pre I))
    · replace o : I \ J ∉ s := by simpa [q] using o
      rw [map_sub]
      exact sub_mem ((mem.1 m).2 I o) (D_mem fun c _ j => h.bot j ((mem.1 k).2 _ fun a => o (up _ a _ (by gcongr; exact erase_subset ..))))
  refine (excess_triangle₄ _ ((toFace f H).preimage (K.face f H).cx.bounds ⊓ (F s ⊓ K.cx.cycles)) _).trans ((add_comm ..).trans_le (add_le_add ?_ ?_))
  · refine (excess_mono₃ bnd le_rfl).trans ((excess_sup_le₂ ..).trans ?_)
    rwa [excess_eq_zero₂.2 (show _ ≤ K.cx.bounds from le_sup_left), zero_add]
  · exact (excess_mono₃ (le_inf cyc le_rfl) le_rfl).trans <| (excess_inf_right_le ..).trans <| (Lin.Map.excess_preimage_le₄ ..).trans (b H n)

end Cube

end SteinbergRankThree.Picard.Homology
