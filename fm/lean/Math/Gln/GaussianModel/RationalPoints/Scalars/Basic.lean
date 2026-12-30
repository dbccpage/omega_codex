import Gln.GaussianModel.RationalPoints.Scalars.Matrix
import Gln.GaussianModel.Foundations.Slopes.MorphismSlopes

noncomputable section
namespace GaussianFoundations
open Lin.Sub Lin.Map Points Filter Topology
variable {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {L : Lin} [Module k L.M] [Linear k L] [Ranked L]

section
variable (f : Matrix κ ι k) (X X' : L.Sub ι) (Y Y' : L.Sub κ)

@[simp] theorem rk_scalar (a : k) : rk (scalar L a) = 1 := by rw [← graph_ofScalar, rk_graph]; simp
theorem rk_kexact : rk (X ⊓ scalarKer f) + rk (X.scalarMap₂ f) = rk X := by simpa using (ofMatrix f).rk_exact X
theorem rk_scalarKer_add : rk (scalarKer f : L.Sub ι) + rk (scalarMap₂ f ⊤ : L.Sub κ) = Nat.card ι := by simpa using rk_kexact f (⊤ : L.Sub ι)
theorem rk_scalarMap_eq_exc_scalarKer : rk (X.scalarMap₂ f) = exc X (scalarKer f) := by simpa using (ofMatrix f).rk_image X
theorem rank_scalarMap_le : rk (X.scalarMap₂ f) ≤ rk X := by simpa using (ofMatrix f).rk_image_le X
theorem rk_kcomap : rk (Y.scalarComap f) = Nat.card ι - exc (scalarMap₂ f ⊤) Y := by simpa using (ofMatrix f).rk_preimage Y
theorem excess_scalarMap_le : exc (X.scalarMap₂ f) (X'.scalarMap₂ f) ≤ exc X X' := by simpa using (ofMatrix f).excess_image_le₄ X X'
theorem excess_scalarComap_le : exc (Y.scalarComap f) (Y'.scalarComap f) ≤ exc Y Y' := by simpa using (ofMatrix f).excess_preimage_le₄ Y Y'
theorem dist_scalarMap_le : dist (X.scalarMap₂ f) (X'.scalarMap₂ f) ≤ dist X X' := by simpa using (ofMatrix f).dist_image_le X X'
theorem dist_kcomap_le : dist (Y.scalarComap f) (Y'.scalarComap f) ≤ dist Y Y' := by simpa using (ofMatrix f).dist_preimage_le Y Y'

theorem excess_scalarMap_eq_excess_scalarComap : exc (X.scalarMap₂ f) Y = exc X (Y.scalarComap f) := by
  have := rk_kexact f (X ⊓ Y.scalarComap f)
  rw [scalarMap_inf_scalarComap, inf_assoc, inf_eq_right.2 (scalarComap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_kexact f X]

@[fun_prop] theorem Lin.Sub.continuous_scalarMap : Continuous (scalarMap₂ (L := L) f) := (LipschitzWith.mk_one (dist_scalarMap_le f)).continuous
@[fun_prop] theorem Lin.Sub.continuous_scalarComap : Continuous (scalarComap (L := L) f) := (LipschitzWith.mk_one (dist_kcomap_le f)).continuous

end

variable {X X' : L.Sub ι} {Y Y' : L.Sub κ}

theorem rank_scalarMap_eq_of_injOn {f : Matrix κ ι k} (h : ∀ x ∈ X, act f x = 0 → x = 0) : rk (X.scalarMap₂ f) = rk X := by
  simpa [show X ⊓ scalarKer f = ⊥ from le_bot_iff.1 fun x m => h x m.1 m.2] using rk_kexact f X

variable [Degrees L] [(Neutral : Class L).HasScalars k] (f : Matrix κ ι k)

instance (priority := 100) : (Bdl : Class L).HasScalars k := Class.HasScalars.mono inferInstance neutral_class_le_bdl

theorem neutral_ofMatrix : Neutral (ofMatrix (L := L) f).graph := Neutral.hasMap_ofMatrix f

theorem mor_ofMatrix : (ofMatrix (L := L) f).Mor 0 0 := mor_zero_iff.2 (neutral_ofMatrix f)

theorem mor_ofMatrix_of_le {D : ι → L.Div} {E : κ → L.Div} (h : ∀ a i, f a i ≠ 0 → D i ≤ E a) : (ofMatrix (L := L) f).Mor D E := by
  have := Fintype.ofFinite ι
  refine .of_entries (a := fun a i => ofScalar (f a i)) (fun a i => ?_) (by simp [act_apply])
  by_cases z : f a i = 0
  · exact Mor.zero.congr (by simp [z])
  · exact ((mor_zero_iff.2 (Neutral.hasMap_ofScalar (f a i))).add_const (D i)).mono (by simp) (by simpa using h a i z)

theorem ht_kfibre (h : Bdl X) (h' : Bdl Y) : ht (X ⊓ Y.scalarComap f) + ht (X.scalarMap₂ f ⊔ Y) ≤ ht X + ht Y := by
  simpa using Lin.Map.ht_fibre (neutral_ofMatrix f) h h'
theorem ht_kexact (h : Bdl X) : ht (X ⊓ scalarKer f) + ht (X.scalarMap₂ f) ≤ ht X := by simpa using ht_kfibre f h Bdl.bot
theorem ht_scalarMap_le (h : Bdl X) : ht (X.scalarMap₂ f) ≤ ht X := by linarith [ht_kexact f h, ht_nonneg (X := X ⊓ scalarKer f) (by in_class)]
theorem ht_kcomap_le (h : Bdl Y) : ht (Y.scalarComap f) ≤ ht Y := by
  have := ht_kfibre f Bdl.top h
  rw [top_inf_eq, ht_top] at this; linarith [ht_nonneg (X := scalarMap₂ f ⊤ ⊔ Y) (by in_class)]

theorem scalarMap_step_le_step [Complete L] (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (l' : X'.scalarMap₂ f ≤ Y') (l : X.scalarMap₂ f ≤ Y) (a : ℝ) :
    (step X' X a).scalarMap₂ f ≤ step Y' Y a := by
  simpa using image_step_le (neutral_ofMatrix f) h h' (by simpa) (by simpa) a

variable {f}

theorem height_scalarMap_eq_of_leftInverse (g : Matrix ι κ k) (h : Bdl X) (e : ∀ x ∈ X, act g (act f x) = x) : ht (X.scalarMap₂ f) = ht X := by
  refine (ht_scalarMap_le f h).antisymm (le_of_eq_of_le (congrArg ht (ext fun x => ?_)) (ht_scalarMap_le g (Bdl.kmap h)))
  exact ⟨fun m => ⟨_, act_mem_scalarMap f m, e x m⟩, by rintro ⟨_, ⟨x, m, rfl⟩, rfl⟩; simpa [e x m] using m⟩

theorem ht_kcomap_eq (h : Bdl Y) (e : Y ≤ scalarMap₂ f ⊤) : ht (Y.scalarComap f) = ht Y :=
  (ht_kcomap_le f h).antisymm (by simpa [scalarMap_scalarComap, e] using ht_scalarMap_le f (Bdl.kcomap (f := f) h))

theorem height_scalarMap_of_scalarKer_le (h : Bdl X) (e : scalarKer f ≤ X) : ht (X.scalarMap₂ f) = ht X :=
  (ht_scalarMap_le f h).antisymm (by simpa [scalarComap_scalarMap, e] using ht_kcomap_le f (Bdl.kmap (f := f) h))

private theorem relImage_restrict (C : L.Sub ι) (l : X ≤ C) : ((ofMatrix f).graph ⊓ C.comap .fst).relImage X = X.scalarMap₂ f := by
  ext; simp only [mem_relImage, mem_scalarMap]
  exact exists_congr fun x => and_congr_right fun m => by simp [Lin.Sub.Rel, mem_graph, l m]

private theorem restrict_aux {C : L.Sub ι} (n : Neutral C) : Neutral ((ofMatrix f).graph ⊓ C.comap .fst) ∧
    ((ofMatrix f).graph ⊓ C.comap .fst).comap .inl = C ⊓ scalarKer f ∧ ((ofMatrix f).graph ⊓ C.comap .fst).map .fst = C :=
  ⟨Neutral.inf (neutral_ofMatrix f) (Neutral.comap n), by ext; simp [mem_graph, and_comm, Pi.zero_def], by simp [map_inf_comap]⟩

theorem height_scalarMap_of_neutral {C : L.Sub ι} (n : Neutral C) (h : Bdl X) (l : C ⊓ scalarKer f ≤ X) (l' : X ≤ C) : ht (X.scalarMap₂ f) = ht X := by
  obtain ⟨n, a, b⟩ := restrict_aux (f := f) n
  rw [← relImage_restrict C l']; exact ht_relImage_eq n h (a ▸ l) (b.symm ▸ l')

theorem alike_scalarMap_of_neutral {C : L.Sub ι} (n : Neutral C) (h : IsSubbundlePair X' X) (l : C ⊓ scalarKer f ≤ X') (l' : X ≤ C) :
    Alike X' X (X'.scalarMap₂ f) (X.scalarMap₂ f) 1 := by
  obtain ⟨n, a, b⟩ := restrict_aux (f := f) n
  rw [← relImage_restrict C l', ← relImage_restrict C (h.le.trans l')]; exact alike_relImage n h (a ▸ l) (b.symm ▸ l')

theorem height_scalarMap_of_inf_scalarKer_eq_bot {C : L.Sub ι} (h : Bdl X) (n : Neutral C) (l : X ≤ C) (inj : C ⊓ scalarKer f = ⊥) : ht (X.scalarMap₂ f) = ht X :=
  height_scalarMap_of_neutral n h (inj ▸ bot_le) l

theorem alike_scalarMap_of_scalarKer_le (h : IsSubbundlePair X' X) (l : scalarKer f ≤ X') : Alike X' X (X'.scalarMap₂ f) (X.scalarMap₂ f) 1 :=
  alike_scalarMap_of_neutral Neutral.top h (inf_le_right.trans l) le_top

variable (f) in
theorem subquotient_scalarMap (h : IsSubbundlePair X' X) : IsSubbundlePair (X'.scalarMap₂ f) (X.scalarMap₂ f) := ⟨Bdl.kmap h.1, Bdl.kmap h.2, scalarMap₂_mono f h.3⟩
variable (f) in
theorem subquotient_scalarComap (h : IsSubbundlePair Y' Y) : IsSubbundlePair (Y'.scalarComap f) (Y.scalarComap f) := ⟨Bdl.kcomap h.1, Bdl.kcomap h.2, scalarComap_mono f h.3⟩

theorem alike_kcomap (h : IsSubbundlePair Y' Y) (l : Y ≤ scalarMap₂ f ⊤) : Alike (Y'.scalarComap f) (Y.scalarComap f) Y' Y 1 := by
  simpa [scalarMap_scalarComap, l, h.le.trans l] using alike_scalarMap_of_scalarKer_le (subquotient_scalarComap f h) (scalarComap_mono f bot_le)

end GaussianFoundations
