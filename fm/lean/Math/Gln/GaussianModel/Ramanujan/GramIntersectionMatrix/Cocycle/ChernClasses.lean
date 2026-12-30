import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.Bundle
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.Main

noncomputable section
namespace RamanujanBound.Variety.Placing
open Matrix Function Chern PowerSeries CategoryTheory
variable {k Φ ι α β : Type} [Field k] [Fintype ι] [Fintype α] [Fintype β] {X : Variety k} {R : Subalgebra k (Φ → k)} {U : X.Placing R}
  {ρ : Φ → Φ → Matrix ι ι k} {τ : Φ → Φ → Matrix α α k} {E F : X.Mod} {n : ℕ}

def Coords.extend (C : U.Coords ρ E) (D : ∀ w, F →ₛₗ[(U.val w : X.A →+* k)] ι → k) (h : ∀ {g e}, e ∈ F.deg g → U.IsVector ρ g (D · e)) :
    U.Coords ρ (E.prod F) where
  coord w := (C.coord w).comp (.fst X.A E F) + (D w).comp (.snd X.A E F)
  vector d := (C.vector d.1).add (h d.2)
  onto w v := let ⟨e, q⟩ := C.onto w v; ⟨(e, 0), by simpa⟩

variable [X.Projective]

theorem cls_eq_of_surjOn (h : X.BundleOfRank E n) (h' : X.BundleOfRank F n) (u : E ⟶ F) (s : X.SurjOn .univ u.hom) : Chern.cls E = Chern.cls F := by
  have := h.finite
  have i : X.InjOn .univ u.hom.ker.subtype := .of_injective Subtype.val_injective
  have e : X.ExactOn .univ _ _ := .of_exact u.hom.exact_subtype_ker_map
  have b := BundleOfRank.kernel i e s h h'
  rw [cls_exact (E' := Mod.ker u) b.1 h.1 h'.1 (E.incl _) u i e s, cls_null, zero_add]
  exact (Mod.null_iff _).2 (Set.eq_empty_of_forall_notMem fun x => (b.flat.freeRank_eq_zero (x := x) trivial).1 (by simpa using b.rank x))

variable {p : ℕ} [CharP k p] [Fact p.Prime] [(plain X).Smooth] {c c' : (BundleGrothendieckRing X)⟦X⟧}

variable (U ρ c) in
def HasChern : Prop := ∃ (E : X.Mod) (_ : U.Coords ρ E), X.BundleOfRank E (Fintype.card ι) ∧ total (Chern.cls E) = c

abbrev char (χ : Φ → Φ → k) (w w' : Φ) : Matrix Unit Unit k := .of fun _ _ => χ w w'

namespace HasChern
theorem const : U.HasChern ρ c → constantCoeff c = 1 := by rintro ⟨E, -, -, rfl⟩; simp

theorem conj [DecidableEq α] (h : U.HasChern ρ c) (card : Fintype.card ι = Fintype.card α) (M : Φ → Matrix ι α k) (reg : ∀ i j, (M · i j) ∈ R)
    (inv : ∀ w, ∃ N : Matrix α ι k, N * M w = 1) (e : ∀ w w', U.pt w = U.pt w' → ρ w w' * M w' = M w * τ w w') : U.HasChern τ c := by
  obtain ⟨E, C, b, rfl⟩ := h
  refine ⟨E, ⟨fun w => (M w).vecMulLinear.comp (C.coord w), fun d => ⟨fun j => ?_, fun q => ?_⟩, fun w => .comp (g := (· ᵥ* M w)) ?_ (C.onto w)⟩, card ▸ b, rfl⟩
  · exact sum_mem fun i => R.mul_mem ((C.vector d).regular i) (reg i j)
  · simp [(C.vector d).move q, e _ _ q]
  · exact vecMul_surjective_iff_exists_left_inverse.2 (inv w)

theorem congr {ρ'} : U.HasChern ρ c → (∀ w w', U.pt w = U.pt w' → ρ w w' = ρ' w w') → U.HasChern ρ' c := fun ⟨E, C, b⟩ e =>
  ⟨E, ⟨C.coord, fun d => ⟨(C.vector d).regular, fun q => e _ _ q ▸ (C.vector d).move q⟩, C.onto⟩, b⟩

variable [X.Integral] [IsAlgClosed k]

theorem coeff_eq_zero : U.HasChern ρ c → Fintype.card ι < n → coeff n c = 0 := fun ⟨_, _, b, e⟩ l => e ▸ coeff_total_eq_zero b l
theorem eq_line {χ} : U.HasChern (char χ) c → ∃ t, c = 1 + C t * .X := fun ⟨_, _, b, e⟩ => ⟨_, e ▸ total_of_rank_one b⟩

theorem prod : U.HasChern ρ c → U.HasChern τ c' → U.HasChern (fun w w' => fromBlocks (ρ w w') 0 0 (τ w w')) (c * c') := by
  rintro ⟨E, C, b, rfl⟩ ⟨F, D, b', rfl⟩
  refine ⟨E.prod F, ⟨fun w => ⟨⟨fun e : E × F => Sum.elim (C.coord w e.1) (D.coord w e.2), ?_⟩, ?_⟩, fun d => ⟨?_, fun q => ?_⟩, fun w v => ?_⟩,
    by simpa using b.prod b', ?_⟩
  · intros; ext (_ | _) <;> simp
  · intros; ext (_ | _) <;> simp
  · exact Sum.forall.2 ⟨(C.vector d.1).regular, (D.vector d.2).regular⟩
  · ext (_ | _) <;> simp [(C.vector d.1).move q, (D.vector d.2).move q, vecMul_fromBlocks]
  · obtain ⟨e, h⟩ := C.onto w (v ∘ .inl)
    obtain ⟨f, h'⟩ := D.onto w (v ∘ .inr)
    exact ⟨(e, f), by simp [h, h']⟩
  · rw [← total_add, cls_exact b.1 (E := E.prod F) (b.prod b').1 b'.1 (E.inl F) (E.snd F) (.of_injective LinearMap.inl_injective)
      (.of_exact .inl_snd) (.of_surjective LinearMap.snd_surjective)]

theorem smul {χ t} : U.HasChern ρ c → U.HasChern (char χ) (1 + C t * .X) → ∃ c', U.HasChern (fun w w' => χ w w' • ρ w w') c' ∧
    coeff (Fintype.card ι) c' = ∑ i ∈ .range (Fintype.card ι + 1), coeff i c * t ^ (Fintype.card ι - i) := by
  rintro ⟨E, C, b, rfl⟩ ⟨F, D, b', l⟩
  obtain ⟨u, hu⟩ : ∃ u : ∀ w, TensorProduct X.A E F →ₛₗ[(U.val w : X.A →+* k)] ι → k, ∀ w e f, u w (e ⊗ₜ f) = D.coord w f () • C.coord w e :=
    ⟨fun w => TensorProduct.lift (.mk₂'ₛₗ _ _ (fun e f => D.coord w f () • C.coord w e) (by simp) (by simp [smul_smul, mul_comm]) (by simp [add_smul])
      (by simp [smul_smul])), fun _ _ _ => rfl⟩
  refine ⟨_, ⟨E.tensor F, ⟨u, fun d => Mod.tensor_induction (C := fun e => U.IsVector _ _ (u · e)) d ?_ (fun _ _ h h' => by simpa using h.add h'),
    fun w v => ?_⟩, by simpa using b.tensor b', rfl⟩, ?_⟩
  · clear d
    rintro g g' e d f d' rfl
    simp only [hu]
    refine ⟨fun i => R.mul_mem ((D.vector d').regular ()) ((C.vector d).regular i), fun {w w'} q => ?_⟩
    rw [(C.vector d).move q, (D.vector d').move q, AddChar.map_add_eq_mul, vecMul_smul, smul_vecMul]
    simp only [smul_smul]
    congr 1
    simp [vecMul]; ring
  · obtain ⟨e, h⟩ := C.onto w v
    obtain ⟨f, h'⟩ := D.onto w 1
    exact ⟨e ⊗ₜ f, by simp [*]⟩
  · simp [cls_tensor b.1 b'.1, coeff_total_mul b b', l]

theorem frobenius {r : ℕ} : U.HasChern ρ c → (∃ n, r = p ^ n) → U.HasChern (fun w w' => (ρ w w').map (· ^ r)) (rescale (r : BundleGrothendieckRing X) c) := by
  rintro ⟨E, C, b, rfl⟩ ⟨n, rfl⟩
  let f := X.frobenius p n
  have (w : Φ) : ∃ u : f.Pull E →ₛₗ[(U.val w : X.A →+* k)] ι → k, ∀ e, u (f.toPull E e) = C.coord w e ^ p ^ n := by
    let _ := Module.compHom (ι → k) (U.val w : X.A →+* k)
    let u : E →ₛₗ[f.ring] ι → k := ⟨⟨(C.coord w · ^ p ^ n), fun _ _ => by ext; simp [add_pow_char_pow]⟩, fun a e =>
      show _ = U.val w (a ^ p ^ n) • (C.coord w e ^ p ^ n) by simp [smul_pow]⟩
    exact ⟨⟨(f.descLin u).toAddHom, (f.descLin u).map_smul⟩, f.descLin_toPull u⟩
  choose u hu using this
  refine ⟨f.pull E, ⟨u, fun d => f.pull_induction (C := fun e => U.IsVector _ _ (u · e)) d ?_ (fun _ _ h h' => by simpa using h.add h'),
    fun w v => ?_⟩, b.pull f, by simp [f, total_frobenius b.1]⟩
  · clear d
    rintro g g' a ha e d rfl
    simp only [map_smulₛₗ, hu]
    refine IsVector.smul ⟨fun i => R.pow_mem ((C.vector d).regular i) _, fun q => funext fun i => ?_⟩ ha
    simp [f, (C.vector d).move q, AddChar.map_nsmul_eq_pow, mul_pow, vecMul, dotProduct, sum_pow_char_pow]
  · obtain ⟨e, h⟩ := C.onto w fun i => (iterateFrobeniusEquiv k p n).symm (v i)
    exact ⟨_, (hu w e).trans (h ▸ funext fun i => (iterateFrobeniusEquiv k p n).apply_symm_apply _)⟩

variable [U.Covers]

omit [IsAlgClosed k] in
theorem _root_.RamanujanBound.Variety.Placing.Coords.cls_quot [Module.Finite X.A F] (C : U.Coords ρ E) (D : U.Coords ρ F) (b : X.BundleOfRank E (Fintype.card ι))
    (u : E ⟶ F) (e : ∀ w e, D.coord w (u e) = C.coord w e) : Chern.cls (F.quot D.null) = Chern.cls E :=
  .symm <| cls_eq_of_surjOn b D.faithful_quot.bundle (u ≫ F.toQuot _) (C.surjOn D.faithful_quot _ e)

omit [IsAlgClosed k] in
theorem unique : U.HasChern ρ c → U.HasChern ρ c' → c = c' := by
  rintro ⟨E, C, b, rfl⟩ ⟨F, D, b', rfl⟩
  have := b.finite
  have := b'.finite
  rw [← C.cls_quot (C.extend D.coord D.vector) b (E.inl F) (by simp [Coords.extend]), D.cls_quot _ b' (E.inr F) (by simp [Coords.extend])]

theorem one [DecidableEq ι] : U.HasChern (fun _ _ => (1 : Matrix ι ι k)) 1 := by
  obtain ⟨c, h⟩ : ∃ c, U.HasChern (fun _ _ => (1 : Matrix ι ι k)) c :=
    ⟨_, X.free (0 : ι → X.G), ⟨fun w => ⟨⟨fun (a : ι →₀ X.A) i => U.val w (a i), by intros; ext; simp⟩, by intros; ext; simp⟩,
      fun d => ⟨fun _ => U.regular _, fun q => funext fun i => by simpa using val_move (Mod.mem_free.1 d i) q⟩,
      fun w v => ⟨Finsupp.equivFunOnFinite.symm fun i => algebraMap k X.A (v i), by simp⟩⟩, bundleOfRank_free ι, rfl⟩
  convert h
  ext (_ | n)
  · simp [h.const]
  have := congr(coeff (n + 1) $(h.unique ((h.frobenius ⟨1, rfl⟩).congr fun _ _ _ => Matrix.map_one _ (by simp [(Fact.out : p.Prime).ne_zero]) (by simp)))).symm
  have z : ((p : ℂ) ^ (n + 1) - 1) • coeff (n + 1) c = 0 := by simpa [Algebra.smul_def, sub_mul, sub_eq_zero] using this
  rw [(smul_eq_zero.1 z).resolve_left (sub_ne_zero.2 (mod_cast (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'))]
  simp

theorem split (h : U.HasChern ρ c) (f : α → ι) (g : β → ι) (bij : Bijective (Sum.elim f g)) (z : ∀ {w w'}, U.pt w = U.pt w' → ∀ i j, ρ w w' (g i) (f j) = 0) :
    ∃ a b, U.HasChern (fun w w' => (ρ w w').submatrix f f) a ∧ U.HasChern (fun w w' => (ρ w w').submatrix g g) b ∧ a * b = c := by
  classical
  obtain ⟨E, C, b, rfl⟩ := h
  have := b.finite
  have onto (w) (u : α → k) (v : β → k) : ∃ d, ∃ e ∈ E.deg d, C.coord w e ∘ f = u ∧ C.coord w e ∘ g = v := by
    obtain ⟨y, h⟩ := bij.1.surjective_comp_right (Sum.elim u v)
    obtain ⟨d, e, m, rfl⟩ := C.exists_homog w y
    exact ⟨d, e, m, congr($h ∘ .inl), congr($h ∘ .inr)⟩
  let D : U.Coords (fun w w' => (ρ w w').submatrix f f) E :=
    ⟨fun w => (LinearMap.funLeft k k f).comp (C.coord w), fun d => ⟨fun _ => (C.vector d).regular _, fun q => funext fun j => by
      simp [(C.vector d).move q, vecMul, dotProduct, ← bij.sum_comp, z q]⟩, fun w u => let ⟨_, e, _, h, _⟩ := onto w u 0; ⟨e, h⟩⟩
  have b' := D.faithful_quot.bundle
  have i : X.InjOn .univ D.null.subtype := .of_injective Subtype.val_injective
  have x : X.ExactOn .univ _ _ := .of_exact (LinearMap.exact_subtype_mkQ D.null)
  have s : X.SurjOn .univ _ := .of_surjective D.null.mkQ_surjective
  have n := BundleOfRank.kernel i x s b b'
  refine ⟨_, _, ⟨_, D.quot, b', rfl⟩, ⟨E.sub D.null, ⟨fun w => ((LinearMap.funLeft k k g).comp (C.coord w)).comp D.null.subtype, ?_, fun w v => ?_⟩,
    by simpa [← Fintype.card_of_bijective bij] using n, rfl⟩, ?_⟩
  · rintro l ⟨e, m⟩ (d : e ∈ E.deg l)
    have (w : Φ) (i) : C.coord w e (f i) = 0 := congr($(D.null_le w m) i)
    exact ⟨fun _ => (C.vector d).regular _, fun q => funext fun j => by simp [(C.vector d).move q, vecMul, dotProduct, ← bij.sum_comp, this]⟩
  · choose d e hd one using fun i => D.exists_homog w ((1 : Matrix α α k) i)
    obtain ⟨l, y, m, z, rfl⟩ := onto w 0 v
    obtain ⟨s, a, n, -, val, m', q⟩ := D.exists_sum hd one (D.vector m)
    have := D.mem_null (sub_mem (E.smul_mem s.mem m) m') fun w => by rw [map_sub, q]; simp
    exact ⟨⟨_, D.null.smul_mem (algebraMap k _ (U.val w s.val)⁻¹) this⟩, by ext; simp [-algebraMap_smul, val, show D.coord w y = 0 from z, n]⟩
  · rw [← total_add, add_comm, cls_exact (E' := E.sub D.null) n.1 b.1 b'.1 (E.incl _) (E.toQuot _) i x s]
end HasChern
end RamanujanBound.Variety.Placing
