import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Tower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Separation

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology 𝔸 FormsAsCovers.Blur.True
open QuaternionForms hiding red ulim
open Grand.Variety (late emb Consts Serves)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓔 : Ground L n} {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {V : Submodule ℚ (Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} [NeZero (2 * frank n - 2)]
  (M : HodgeModel 𝓔 𝓖 𝔾 V stable A) {γ : V} (theta : γ.1 ∈ thetas n) {ι : Type} [Fintype ι]

def hodgeOrigin : Origin M.X.tower :=
  ⟨M.x.compAddMonoidHom (LinearMap.toSpanSingleton ℚ V γ).toAddMonoidHom, fun _ => M.scalar _, fun z => (M.scalars z).ge ⟨_, ⟨γ, theta, rfl⟩, rfl⟩⟩

def shtukaContacts (β : Set (Diagonal.Label n)) : Contacts M.X.F := fun E _ y x => ∃ h ∈ β, ∃ y' x' : SitedFieldEmbedding (Sht (matrices L) n) (lin E), Contact.IsContact y' x' ∧
  ∀ a, Contact.value y' a = y (emb _ _ (Diagonal.translate h a)) ∧ Contact.value x' a = x (emb _ _ a)

theorem exists_cell {ψ : ι → Exponent n} (mem : ∀ j, (ψ j).val ∈ V) (gen : (hodgeOrigin M theta).Generates fun j => M.x ⟨_, mem j⟩) :
    ∃ β ∈ 𝓝 1, ∀ {Φ : Type} [OpField Φ] [Consts (Op 𝓔.k.lin) Φ] [Serves (Op 𝓔.k.lin) Φ] (𝓥 : Valuations (Op 𝓔.k.lin) M.X.F Φ),
      (∀ E [VField E] y x, 𝓥.contacts E y x → shtukaContacts M β E y x) → HasPairs gen.graded 𝓥.contacts → 𝓥.IsThick M.X.tower := by
  have p := div_pos tolerance_pos (three_pos (α := ℝ))
  obtain ⟨τ, mτ, unit, h⟩ := gen.exists_near (𝓐 := .range (emb (Op (Sht (matrices L) n)) M.X.F)) (by rintro g _ ⟨a, rfl⟩; exact ⟨g • a, map_smul ..⟩) (fun j w z ε q => by
    by_cases e : ψ j = 0
    · have m := diag_mem ((hodgeOrigin M theta).mem z.le)
      have s := ((hodgeOrigin M theta).scalar w).map (UltraPower.diag late)
      exact ⟨1, isUnit_one, ⟨1, by rw [show (⟨_, mem j⟩ : V) = 0 from Subtype.ext (by simp [e]), AddChar.map_zero_eq_one, map_one, mul_one]⟩,
        _, m, _, m, s.isUnit, by rw [s.odd_eq_self, map_one, map_one, one_mul, sub_self, norm_zero]; exact q.le⟩
    obtain ⟨i, r⟩ := (M.tame (mem j) e z q).exists
    exact ⟨_, (M.scalar _).isUnit.mul (((𝓖.u (ψ j) i).rep.isUnit.map Volume.ofMap).map _),
      ⟨_, by rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]⟩, r⟩) p
  simp only [Set.exists_range_iff] at h
  choose a σ mσ near using h
  choose θ pos congruent using fun j => Contact.matrix_congruence (a j) (half_pos p)
  obtain ⟨r, r0, small⟩ := (eventually_all.2 fun j => eventually_le_nhds (pos j)).exists_gt
  refine ⟨_, eventually_all.2 fun j => Diagonal.eventually_translate 1 (a j) (half_pos p), fun 𝓥 real => gen.isThick
    ⟨τ, σ, fun j => emb _ _ (a j), unit, mτ, mσ, near, r, r0, fun E _ y x c j => ?_⟩⟩
  obtain ⟨h, m, y', x', contact, e⟩ := real E y x c
  have := (congruent j E y' x' contact).le
  rw [(e _).1, (e _).2] at this
  grw [small j, ← sub_add_sub_cancel _ (y (emb _ _ (Diagonal.translate h (a j)))), rks_add_le, this, rks_le_rank, ← map_sub, ← map_sub, OpHom.rank_map, OpHom.rank_map]
  have := m j
  rw [Diagonal.translate_one] at this; linarith

end FormsAsCovers.Blur.Dense
