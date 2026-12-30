import Gln.GaussianModel.Ramanujan.HodgeSign.ConicBundle.Relation
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Main
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.SubvarietyDegree
import Gln.GaussianModel.Ramanujan.Variety.Dimension.RegularSequences

namespace RamanujanBound.Sign

open Function Variety Covering Test

variable {k : Type} [Field k] {X W V : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ Γ M}

def homOver {C : X.Covering Γ} {D : V.Covering Γ} {E : W.Covering Γ} (π : D.Hom C) (g : E.Hom C) (σ : Map W V) (e : π.toMap.comp σ = g.toMap) :
    E.Hom D :=
  have mem {w} : w ∈ E.Z ↔ σ.pt w ∈ D.Z := by rw [π.mem_Z, ← Map.pt_comp, e, g.mem_Z]
  ⟨σ, mem, fun z l => by simp only [π.move_eq (mem.1 z) (σ.pt_mono l), ← Map.pt_comp, e, g.move_eq z l]⟩

theorem chern_sum [W.Projective] {C : W.Covering Γ} {ι : Type} (s : Finset ι) (g : ι → W.G) (t : C.Test ρ) :
    chern (∑ i ∈ s, g i) t = ∑ i ∈ s, chern (g i) t := by
  induction s using Finset.cons_induction <;> simp [chern_add, *]

namespace Conic

variable {n : ℕ} {y : Fin n → W.Form} (Q : Conic y) {B : W.Params}

def line : Q.V.System (Option Unit) where
  deg := (Q.v 0).deg
  val s := s.elim (∏ i, Q.u i).val fun _ => (Q.v 0).val
  mem s := by cases s; exacts [by simpa [Q.deg_zero] using (∏ i, Q.u i).mem, (Q.v 0).mem]
  irr_le := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨le, hP⟩ => ?_
    obtain ⟨i, m⟩ : ∃ i, (Q.u i).val ∈ P := by simpa [Ideal.IsPrime.prod_mem_iff] using le (Ideal.subset_span ⟨none, rfl⟩)
    exact (Q.irr_le P).2 (.inr ⟨i, 0, i.zero_le, m, le (Ideal.subset_span ⟨some (), rfl⟩)⟩)

theorem generated (h : W.Generated (∑ j, (y j).deg)) : Q.V.Generated (Q.π.deg (∑ j, (y j).deg) + (Q.u (.last n)).deg) := fun x => by
  obtain ⟨s, t, hs, ht, free⟩ := Q.exists_pencil (.last n)
  have : (fun l => if Fin.last n ≤ l then 1 else 0) = (Pi.single (.last n) 1 : _ → ℤ) := by ext; simp [Pi.single_apply]
  obtain ne | ne := free x
  · exact add_mem (h.comap Q.π x) (Q.e.injective (a₁ := s.deg) (a₂ := (Q.u (.last n)).deg) (by rw [hs, this, Q.e_u]) ▸ ⟨_, s.mem, ne⟩)
  · refine ⟨t.val, ?_, ne⟩
    convert t.mem
    exact Q.e.injective (by rw [ht, this, map_add, Q.e_deg]; simp)

theorem dominant [IsDomain Q.V.A] [Q.V.Integral] {f : Map W X} [f.Linear] (h : B.Free f.alg) :
    ((B.comap Q.π).sum (.single Q.line)).Dominant (f.comp Q.π) := by
  obtain ⟨ψ, a, b, c⟩ := h.lift (MvPolynomial ((B.ι ⊕ Unit) ⊕ B.τ ⊕ Unit) X.A) (IsScalarTower.toAlgHom ..) (.X ∘ .inl ∘ .inl) (.X ∘ .inr ∘ .inl)
  obtain ⟨φ, ring, u, v⟩ := Q.exists_lift ψ (Fin.snoc 1 (.X (.inl (.inr ())))) (Fin.cons (.X (.inr (.inr ()))) fun j => ψ (y j).val) (by simp)
  refine Params.dominant_of_point Q.V.generic fun G z m => ?_
  have : φ.toRingHom.comp (MvPolynomial.eval₂Hom (f.comp Q.π).ring
      (Sum.elim ((B.comap Q.π).sum (.single Q.line)).lead ((B.comap Q.π).sum (.single Q.line)).eqn)) = .id _ :=
    MvPolynomial.ringHom_ext (by simpa [ring] using a) (by rintro ((_ | _) | _ | _) <;> simp [ring, b, c, line, u, v, Fin.prod_univ_castSucc])
  rw [Q.V.generic_eq_bot, Ideal.mem_bot] at z
  obtain rfl : G = 0 := (RingHom.congr_fun this G).symm.trans ((congrArg φ z).trans φ.map_zero)
  simp

theorem regular [IsDomain X.A] {f : X.A →ₐ[k] W.A} (h : B.Free f) (ne : ∀ j, (y j).val ∉ B.ideal) : (B.comap Q.π).Regular := by
  suffices ∀ l : List B.τ, l.Nodup → Q.V.RegularSeq Q.V.A (l.map fun v => Q.π.ring (B.eqn v)) by
    simpa [Params.Regular, Params.forms, comp_def] using this _ Finset.univ.nodup_toList
  refine fun l nodup => regularSeq_iff.2 fun x _ i lt m mem => ⟨1, x.ideal.one_notMem, ?_⟩
  rw [List.length_map] at lt
  obtain ⟨prime, new⟩ := h.prime {v | v ∈ l.take i}
  have ne j : (y j).val ∉ Ideal.span (B.eqn '' {v | v ∈ l.take i}) := mt (Ideal.span_mono (Set.image_subset_range ..) ·) (ne j)
  have : Ideal.ofList ((l.map fun v => Q.π.ring (B.eqn v)).take i) • (⊤ : Ideal Q.V.A) = (Ideal.span (B.eqn '' {v | v ∈ l.take i})).map Q.π.ring := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.map_span, ← List.map_take, Ideal.ofList]
    congr 1; ext; simp only [List.mem_map, Set.mem_image, exists_exists_and_eq_and]; rfl
  rw [this, List.getElem_map] at mem
  rw [this, one_smul]
  refine ((Q.isPrime_map _ ne).mem_or_mem mem).resolve_left (mt (Q.mem_map_iff _ ne).1 (new _ fun m => ?_))
  obtain ⟨j, lt, e⟩ := List.mem_take_iff_getElem.1 m
  rw [nodup.getElem_inj_iff] at e
  omega

theorem transverse {f : X.A →ₐ[k] W.A} (h : B.Free f) (x : Q.V.Point) (ne : ∀ i, (Q.u i).val ∉ x.ideal) (le : (B.comap Q.π).ideal ≤ x.ideal) :
    (B.comap Q.π).Transverse x := by
  classical
  obtain ⟨K, _, _, e, he⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (e : Q.V.A →ₐ[k] K), ∀ a, e a = 0 ↔ a ∈ x.ideal :=
    ⟨x.ideal.ResidueField, _, _, IsScalarTower.toAlgHom .., fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  intro a m w
  let i := TrivSqZeroExt.inlAlgHom k K K
  obtain ⟨ψ, h₁, h₂, h₃⟩ := h.lift _ (i.comp (e.comp (Q.π.alg.comp f))) (fun j => i (e (Q.π.ring (B.lead j))))
    fun v => .inr (if v = w then 1 else 0)
  have fst := h.ext ((TrivSqZeroExt.fstHom k K K).comp ψ) (e.comp Q.π.alg) (by simp [h₁, i]) (by simp [h₂, i])
    fun v => (congrArg TrivSqZeroExt.fst (h₃ v)).trans ((he _).2 ((B.comap Q.π).ideal_le.1 le v)).symm
  have ne j := mt (he _).1 (ne j)
  obtain ⟨φ, ring, u, v⟩ := Q.exists_lift ψ (fun j => i (e (Q.u j).val))
    (Fin.cons (i (e (Q.v 0).val)) fun j => i (e (Q.u j.castSucc).val)⁻¹ * ψ (y j).val) fun j => by simp [← mul_assoc, ← map_mul, ne]
  simp only [AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply, Map.alg_apply] at fst
  have fst : ∀ p, (φ p).fst = e p := Q.ring_induction (by simp [ring, fst]) (by simp +contextual) <| by
    rintro p (j | j) h
    · simp [h, u, i]
    · cases j using Fin.cases <;> simp [h, v, i, fst, ← Q.val_rel, ne]
  have : (φ (∑ v, a v * Q.π.ring (B.eqn v))).snd = 0 := Submodule.mul_induction_on (C := fun p => (φ p).snd = 0) (sq x.ideal ▸ m)
    (fun s hs t ht => by simp [fst, (he s).2 hs, (he t).2 ht]) (by simp +contextual)
  simpa [TrivSqZeroExt.snd_sum, ring, h₃, fst, he] using this

end Conic

theorem Datum.negligible [IsGround k] [IsDomain X.A] {C₀ : X.Covering Γ} {l : ℂ} {g : M} (S : Datum C₀ ρ l g) {N : Set M} (H : C₀.Averages ρ N)
    {a c : ℕ} (pos : c ≠ 0) (hl : c * l = 2 * (a + c)) : g ∈ N := by
  obtain ⟨W, C, f, B, free, J, y₀, ne, A, sum_deg, gen, ξ, prim, θ₀, carries, sum, Y, _, _, _, E, hE, ι, _, imm, all, eqn, dim, ample, value⟩ := S
  obtain ⟨n, y, θ, ne, sum_deg, carries, sum⟩ : ∃ (n : ℕ) (y : Fin n → W.Form) (θ : Fin n → C.Test ρ), (∀ j, (y j).val ∉ B.ideal) ∧
      ∑ j, (y j).deg = A ∧ (∀ j, Carries B A ξ (y j) (θ j)) ∧ B.theta (∑ j, θ j) = l • B.theta ξ :=
    have e := (Fintype.equivFin J).symm
    ⟨_, y₀ ∘ e, θ₀ ∘ e, fun _ => ne _, (e.sum_comp _).trans sum_deg, fun _ => carries _, by rw [← sum, ← e.sum_comp]; rfl⟩
  obtain ⟨Q⟩ : Nonempty (Conic y) := inferInstance
  have := free.isDomain
  have := free.isPrime
  have ne0 j : (y j).val ≠ 0 := fun e => ne j (by simp [e])
  have := Q.isDomain ne0
  have := Q.smooth carries
  let π := C.hom Q.π
  obtain ⟨σ, _, sec, one, zero⟩ : ∃ σ : C.Hom (C.comap Q.π), σ.Linear ∧ π.comp σ = .id C ∧ (∀ i, σ.form (Q.u i) = 1) ∧ σ.ring (Q.v 0).val = 0 :=
    have ⟨σ, lin, e, h⟩ := Q.exists_section
    ⟨homOver π (.id C) σ e, lin, hom_ext e, h⟩
  have sec' : Q.π.comp σ.toMap = .id W := congrArg Hom.toMap sec
  have ring t : σ.ring (Q.π.ring t) = t := congr($(sec').ring t)
  have imm₀ := Map.Immersion.of_section sec'
  have imm := imm₀.comp imm
  have : Q.V.Integral := .of_point (σ.pt (ι.pt Y.generic))
  have : W.Integral := .of_point (ι.pt Y.generic)
  choose b h₁ h₂ h₃ h₄ using fun j => Q.exists_test ne0 π rfl (carries j)
  set s := (Q.u (.last n)).deg
  set ω := a • Q.π.deg A + c • (Q.v 0).deg + c • (Q.π.deg A + s)
  have line : Q.V.Generated (Q.v 0).deg := .of_forms Q.line.mem Q.line.irr_le
  have gen' : Q.V.Generated (Q.π.deg A + s) := sum_deg ▸ Q.generated (sum_deg ▸ gen)
  have hω : Q.V.Generated ω := (((gen.comap Q.π).nsmul a).add (line.nsmul c)).add (gen'.nsmul c)
  let φ := π.pull ξ - (c / (a + c) : ℂ) • ∑ j, b j
  have relation : (B.comap Q.π).theta (chern ω φ) = 0 := by
    have e₀ : (B.comap Q.π).theta (chern (Q.π.deg A) (π.pull ξ)) = 0 := by simpa [B.pull_theta, π.pull_chern] using congrArg π.pull prim
    have e₁ : (B.comap Q.π).theta (chern (Q.π.deg A) (∑ j, b j)) =
        (B.comap Q.π).theta (chern (Q.v 0).deg (π.pull ξ)) - (B.comap Q.π).theta (chern s (π.pull ξ)) := by
      rw [Q.deg_zero, chern_sum, Fin.sum_univ_castSucc, map_add, add_sub_cancel_right]
      simp only [map_sum]; exact Finset.sum_congr rfl fun j _ => h₁ j
    have e₂ : (B.comap Q.π).theta (chern s (∑ j, b j)) = l • (B.comap Q.π).theta (chern s (π.pull ξ)) := by
      simp only [map_sum, h₂]
      simpa [B.pull_theta, Params.theta_chern] using congr(chern s (π.pull $sum))
    have e₃ : chern (Q.v 0).deg (∑ j, b j) = 0 := by simp [h₃]
    have : (a + c : ℂ) ≠ 0 := by norm_cast; omega
    simp only [φ, ω, chern_add, chern_nsmul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, map_sub, e₀, e₁, e₂, e₃, map_zero]
    match_scalars <;> field_simp
    · ring
    · linear_combination -c * hl
  have le : (B.comap Q.π).ideal ≤ ((σ.toMap.comp ι.toMap).pt Y.generic).ideal :=
    (B.comap Q.π).ideal_le.2 fun v => (Map.mem_pt _ ((B.comap Q.π).eqn_mem v)).2 (by simp [ring, eqn])
  have smooth := imm.smooth fun y _ => hE.out y (all y)
  obtain ⟨r, generate, big⟩ := ((eventually_generate hω (z := (σ.toMap.comp ι.toMap).pt Y.generic) fun x l => by
    obtain ⟨x, -, rfl⟩ := Map.exists_ge _ l
    rw [Map.pt_comp]
    have ample := ample x
    generalize ι.pt x = w at ample
    have hu i : (Q.u i).deg ∈ (σ.pt w).cone := ⟨_, (Q.u i).mem, by rw [σ.mem_pt (Q.u i).mem, ← σ.form_val, one]; exact w.ideal.one_notMem⟩
    have hπ {g} (m : g ∈ w.cone) : Q.π.deg g ∈ (σ.pt w).cone := Q.π.mem_cone (by rwa [← Map.pt_comp, sec', Map.pt_id])
    intro g
    obtain ⟨m, hm⟩ := ample (Q.e g).1
    obtain ⟨r, l₁, l₂⟩ := ((Filter.eventually_ge_atTop m).and (Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop ((Q.e g).2 i).natAbs)).exists
    obtain ⟨d, hd⟩ := exists_add_of_le (l₁.trans (Nat.le_mul_of_pos_right r (show 0 < a + c by omega)))
    have e (g : Q.V.G) : g = Q.π.deg (Q.e g).1 + ∑ i, (Q.e g).2 i • (Q.u i).deg :=
      Q.e.injective (by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])
    use r
    rw [e (g + r • ω)]
    refine add_mem (hπ ?_) (sum_mem fun i _ => ?_)
    · convert add_mem hm (nsmul_mem (gen w) d) using 1
      simp only [add_assoc, ← add_smul, ← hd]; simp [ω, s]; module
    · have : 0 ≤ (Q.e (g + r • ω)).2 i := by
        have := l₂ i
        have : (r : ℤ) ≤ r * c := le_mul_of_one_le_right (by simp) (by omega)
        by_cases h : i = .last n <;> simp [ω, s, Pi.single_apply] <;> split_ifs <;> omega
      rw [← Int.toNat_of_nonneg this, natCast_zsmul]; exact nsmul_mem (hu i) _).and (Filter.eventually_ne_atTop 0)).exists
  have key := H.lefschetz (f.comp π) (B.comap Q.π) (hω.nsmul r) Q.line (Q.dominant free) ?_ (Q.regular free ne) ?_
    ((σ.comp ι).mem_Z.1 (all Y.generic)) le (fun x l => ?_) smooth ?_ generate (φ := φ) (by simp [chern_nsmul, relation])
  · convert key
    have : (σ.comp ι).pull φ = E.point ρ Y.generic g := by
      rw [Hom.pull_comp, ← value]; simp [φ, h₄ _ σ zero, ← Hom.pull_comp π, sec, Hom.pull_id]
    rw [← (σ.comp ι).degreeOn_pull imm.embeds (all _), this, degreeOn_point (all _) generic_le]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero big pos)
    convert (((gen.comap Q.π).nsmul (r * a)).add (line.nsmul d)).add (gen'.nsmul (r * c)) Q.V.generic using 1
    simp only [ω, Conic.line, smul_add, smul_smul, hd]; module
  · have := Q.isPrime_map B.ideal ne
    rw [← B.ideal_comap] at this
    have : IsDomain (Q.V.cut (B.comap Q.π).ideal).A := Ideal.Quotient.isDomain _
    exact .of_point ((Q.V.range_pt_cut _).ge le).choose
  · exact Q.transverse free x (fun i => by
      obtain ⟨x, -, rfl⟩ := Map.exists_ge (σ.toMap.comp ι.toMap) l
      rw [Map.pt_comp, σ.mem_pt (Q.u i).mem, ← σ.form_val, one]; exact Ideal.one_notMem _) (le.trans l)
  · refine lt_of_eq_of_lt (congrArg (2 * · + _) ((imm.dim_pt _).trans dim_generic)) ?_
    refine dim.trans_lt (dim_generic (X := W) ▸ imm₀.dim_pt W.generic ▸ Point.dim_lt_of_ne fun e => Q.v_ne ne0 0 ?_)
    rw [← Ideal.mem_bot, ← Q.V.generic_eq_bot, ← e, σ.mem_pt (Q.v 0).mem, zero]; simp

end RamanujanBound.Sign
