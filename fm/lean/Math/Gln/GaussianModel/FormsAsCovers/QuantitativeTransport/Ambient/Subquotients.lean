import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Ambient.CompleteLength
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Defs
import Gln.GaussianModel.AllRanks.Transport.CodeNearIsomorphisms
import Gln.GaussianModel.AllRanks.Variety.Mixture

noncomputable section
namespace FormsAsCovers.Rate
open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound GenericFibreTheory.Rational Set
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev)
open Matrix (scalar)

variable {K ι : Type} [OpField K] [Fintype ι] [DecidableEq ι]

theorem exists_into {S T : Set Site} (J : Site ↪ Site) (c : S.Countable) (d : T.Countable) : ∃ g : 𝔖, (∀ s ∈ S, g s = s) ∧ g '' (T \ S) ⊆ range J \ T := by
  refine (Grand.Transport.exists_perm_into c d (O := range J \ T) fun h => ?_).imp fun _ h => ⟨h.1, h.2.trans sdiff_subset⟩
  obtain ⟨u, -, n⟩ := Site.exists_new Unit ((h.of_sdiff d).preimage J.injective)
  simpa using n

theorem exists_ev {s : K} (h : Lies (range even) s) : ∃ t, ev t = s := by
  obtain ⟨T, sub, c, l⟩ := h.exists_countable
  obtain ⟨T, rfl⟩ := subset_range_iff_exists_image_eq.1 sub
  obtain ⟨g, e⟩ := Site.exists_extend (countable_of_injective_of_countable_image even.injective.injOn c) even.injective.injOn
  exact ⟨g⁻¹ • s, (move_eq even ((l.image g⁻¹).mono (by rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩; simpa [← e t m])) e).trans (by simp)⟩

theorem scalar_comm {e : Matrix ι ι K} (l : Lies (range odd) e) (c : K) : scalar ι (ev c) * e = e * scalar ι (ev c) := by
  ext i j
  obtain ⟨t, h⟩ := Grand.Variety.exists_oddEmbedding_eq ((l.apply i).apply j)
  simpa [← h] using (Grand.Variety.evenEmbedding_apart_oddEmbedding c t).commute.eq

theorem exists_odd (e : Matrix ι ι K) (h : ∀ c : K, e * scalar ι (ev c) * e = scalar ι (ev c) * e) : ∃ f, Lies (range odd) f ∧ f * e = e ∧ e * f = f := by
  obtain ⟨A, c, l⟩ := exists_lies e
  obtain ⟨g, fix, into⟩ := exists_into (S := A ∩ range odd) even (c.mono inter_subset_left) c
  obtain ⟨θ, u, o, eq⟩ : ∃ θ : K, IsUnit θ ∧ Lies (range even) θ ∧ ∀ i j, θ * e i j = g • e i j * θ := by
    obtain ⟨x, sub⟩ := countable_iff_exists_subset_range.1 (countable_range fun p : ι × ι => e p.1 p.2)
    obtain ⟨θ, u, o, eq⟩ := OpField.swaps g _ x (c.mono inter_subset_left) fix
    obtain ⟨T, off, t, o⟩ := o.exists_countable
    obtain ⟨k, keep, sub'⟩ := exists_into even (c.union (c.image g)) t
    refine ⟨k • θ, u.map (MulSemiringAction.toRingHom _ K k), (o.image k).mono (image_subset_iff.2 fun s m => ?_), fun i j => ?_⟩
    · by_cases i : s ∈ A ∪ g '' A
      swap; exact (sub' ⟨s, ⟨m, i⟩, rfl⟩).1
      rw [mem_preimage, keep s i]
      obtain i | ⟨s, i, rfl⟩ := i
      · exact (TestsBoundedBy.even_or_odd s).resolve_right fun n => off m ⟨i, n⟩
      · exact (into ⟨s, ⟨i, fun n => off m ((fix s n).symm ▸ n)⟩, rfl⟩).1
    · obtain ⟨n, q⟩ := sub ⟨(i, j), rfl⟩
      have l := (l.apply i).apply j
      simpa only [q, smul_mul', l.fixed fun s m => keep s (.inl m), (l.image g).fixed fun s m => keep s (.inr m)] using congr(k • $(eq n))
  obtain ⟨t, rfl⟩ := exists_ev o
  obtain ⟨t, rfl⟩ : IsUnit t := by simpa [isUnit_iff_rank] using u
  have inv : scalar ι (ev t.1) * scalar ι (ev t⁻¹.1) = 1 := by simp only [← map_mul, t.mul_inv, map_one]
  replace eq : scalar ι (ev t.1) * e = g • e * scalar ι (ev t.1) := by ext; simpa using eq ..
  replace eq : g • e = scalar ι (ev t.1) * e * scalar ι (ev t⁻¹.1) := by rw [eq, mul_assoc, inv, mul_one]
  obtain ⟨k, keep, sub⟩ := exists_into odd c (c.image g)
  have mul (x y : Matrix ι ι K) : k • (x * y) = k • x * k • y := by ext; simp [Matrix.mul_apply, Finset.smul_sum]
  refine ⟨k • g • e, ((l.image g).image k).mono ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    by_cases i : s ∈ range odd
    · rwa [fix s ⟨m, i⟩, keep s m]
    · exact (sub ⟨_, ⟨⟨s, m, rfl⟩, (into ⟨s, ⟨m, fun n => i n.2⟩, rfl⟩).2⟩, rfl⟩).1
  · have : g • e * e = e := by rw [eq, mul_assoc _ e, mul_assoc, h, ← mul_assoc, inv, one_mul]
    simpa only [mul, l.fixed keep] using congr(k • $this)
  · have : e * g • e = g • e := by simp only [eq, ← mul_assoc, h]
    simpa only [mul, l.fixed keep] using congr(k • $this)

theorem exists_odd_retraction {X : Spaces Kᵐᵒᵖ} (φ : X ⟶ free K ι) [Mono φ] (h : ∀ c : K, ∃ u, u ≫ φ = φ ≫ mat (scalar ι (ev c))) :
    ∃ p, φ ≫ p = 𝟙 _ ∧ ∃ e, Lies (range odd) e ∧ p ≫ φ = mat e := by
  obtain ⟨p, r⟩ := exists_retraction φ
  obtain ⟨e, q⟩ := mat_surjective (p ≫ φ)
  obtain ⟨f, l, a, b⟩ := exists_odd e fun c => mat_injective <| (h c).elim fun u h => by simp only [← mat_comp, q, Category.assoc, ← h, ← reassoc_of% h, reassoc_of% r]
  refine ⟨mat f ≫ p, ?_, f, l, by rw [Category.assoc, ← q, mat_comp, b]⟩
  simpa only [← mat_comp, q, Category.assoc, reassoc_of% r, r, Category.comp_id] using congr(φ ≫ mat $a ≫ p)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] (ρ : B →+* K)

variable (𝒜) in
abbrev ambientMod : GrMod 𝒜 (Spaces Kᵐᵒᵖ) := .mk' (fun _ => free K Unit) (fun _ _ x _ => mat (scalar Unit (ρ x))) (fun _ _ _ _ _ _ => by simp only [map_add])
  (fun _ _ => by simp only [map_one, mat_one]) fun _ _ _ _ _ _ _ _ => by simp only [map_mul, mat_comp]

structure Presentation (M : GrMod 𝒜 (Spaces Kᵐᵒᵖ)) where
  ι : Type
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
  i (a) : M.obj a ⟶ free K ι
  p (a) : free K ι ⟶ M.obj a
  split (a) : i a ≫ p a = 𝟙 _
  lies (a) : ∃ e, Lies (range odd) e ∧ p a ≫ i a = mat e
  act {a b s} : s ∈ 𝒜 (b - a) → M.act a b s = i a ≫ mat (scalar ι (ρ s)) ≫ p b

attribute [instance] Presentation.fintype Presentation.dec

theorem lies_mul {ι κ μ : Type} [Fintype κ] {T} {a : Matrix ι κ K} {b : Matrix κ μ K} (h : Lies T a) (k : Lies T b) : Lies T (a * b) :=
  (lies_prod.2 ⟨h, k⟩).of fun g e => .trans (by ext; simp [Matrix.mul_apply, Finset.smul_sum]) congr($e.1 * $e.2)

namespace Presentation
variable {ρ} {M N : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (P : Presentation ρ M)

theorem comm (a) (c : K) : P.p a ≫ P.i a ≫ mat (scalar P.ι (ev c)) = mat (scalar P.ι (ev c)) ≫ P.p a ≫ P.i a := by
  obtain ⟨e, l, h⟩ := P.lies a
  rw [← Category.assoc, h, mat_comp, mat_comp, scalar_comm l]

theorem sum (P : Presentation ρ M) (Q : Presentation ρ N) : Nonempty (Presentation ρ (M ⊞ N)) := by
  have total a : (biprod.fst : M ⊞ N ⟶ _).app a ≫ (biprod.inl : _ ⟶ M ⊞ N).app a + (biprod.snd : M ⊞ N ⟶ _).app a ≫ (biprod.inr : _ ⟶ M ⊞ N).app a = 𝟙 _ :=
    GrMod.congr_app biprod.total a
  have comp {X Y Z : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (f : X ⟶ Y) (g : Y ⟶ Z) a {T} (u : _ ⟶ T) : f.app a ≫ g.app a ≫ u = (f ≫ g).app a ≫ u := (Category.assoc ..).symm
  refine ⟨P.ι ⊕ Q.ι, fun a => (biprod.fst : M ⊞ N ⟶ _).app a ≫ P.i a ≫ mat (.fromRows 1 0) + (biprod.snd : M ⊞ N ⟶ _).app a ≫ Q.i a ≫ mat (.fromRows 0 1),
    fun a => mat (.fromCols 1 0) ≫ P.p a ≫ (biprod.inl : _ ⟶ M ⊞ N).app a + mat (.fromCols 0 1) ≫ Q.p a ≫ (biprod.inr : _ ⟶ M ⊞ N).app a, fun a => ?_, fun a => ?_,
    fun {a b s} m => ?_⟩
  · simpa [mat_comp_assoc, Matrix.fromCols_mul_fromRows, reassoc_of% P.split, reassoc_of% Q.split, -Matrix.fromRows_mul, -Matrix.mul_fromCols] using total a
  · obtain ⟨⟨e, l, x⟩, f, k, y⟩ := And.intro (P.lies a) (Q.lies a)
    refine ⟨.fromBlocks e 0 0 f, (lies_prod.2 ⟨l, k⟩).of fun g h => by simp_all [Matrix.fromBlocks_smul], ?_⟩
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd]
    rw [show Matrix.fromBlocks e 0 0 f = .fromBlocks e 0 0 0 + .fromBlocks 0 0 0 f by simp [Matrix.fromBlocks_add]]
    simp [reassoc_of% x, reassoc_of% y, mat_comp]
    congr 2 <;> ext (_ | _) (_ | _) <;> simp
  · have : scalar (P.ι ⊕ Q.ι) (ρ s) = .fromBlocks (scalar _ (ρ s)) 0 0 (scalar _ (ρ s)) := by simp
    conv_lhs => rw [← Category.comp_id ((M ⊞ N).act a b s), ← total, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, GrMod.Hom.comm, GrMod.Hom.comm, P.act m, Q.act m]
    simp only [this, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, mat_comp_assoc, Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp

variable (const : ∀ c : K, ∃ s ∈ 𝒜 0, ρ s = ev c)
include const

theorem exists_end (a) (c : K) : ∃ s, M.act a a s ≫ P.i a = P.i a ≫ mat (scalar P.ι (ev c)) ∧ P.p a ≫ M.act a a s = mat (scalar P.ι (ev c)) ≫ P.p a := by
  obtain ⟨s, m, e⟩ := const c
  refine ⟨s, ?_, ?_⟩ <;> rw [P.act (by simpa), e]
  · simp only [Category.assoc, ← comm, reassoc_of% P.split]
  · rw [reassoc_of% P.comm, P.split, Category.comp_id]

theorem sub (P : Presentation ρ M) (f : N ⟶ M) [Mono f] : Nonempty (Presentation ρ N) := by
  have mono (a) : Mono (f.app a ≫ P.i a) := mono_comp' ((GrMod.eval 𝒜 _ a).map_mono f) (mono_of_mono_fac (P.split a))
  choose p r e l h using fun a => exists_odd_retraction (f.app a ≫ P.i a) fun c =>
    let ⟨s, h, _⟩ := P.exists_end const a c; ⟨N.act a a s, by rw [← Category.assoc, f.comm, Category.assoc, h, Category.assoc]⟩
  simp only [Category.assoc] at r
  refine ⟨P.ι, fun a => f.app a ≫ P.i a, fun a => P.p a ≫ P.i a ≫ p a, by simp [reassoc_of% P.split, r], fun a => ?_, fun m => ?_⟩
  · obtain ⟨g, k, x⟩ := P.lies a
    exact ⟨_, lies_mul (l a) k, by simp only [← mat_comp, ← h, ← x, Category.assoc]⟩
  · rw [Category.assoc, ← reassoc_of% P.act m, ← reassoc_of% f.comm, r, Category.comp_id]

theorem quot (P : Presentation ρ M) (f : M ⟶ N) [Epi f] : Nonempty (Presentation ρ N) := by
  have key a : ∃ i, i ≫ P.p a ≫ f.app a = 𝟙 _ ∧ ∃ e, Lies (range odd) e ∧ P.p a ≫ f.app a ≫ i = mat (ι := P.ι) (κ := P.ι) e := by
    have : Epi (P.p a ≫ f.app a) := epi_comp' (epi_of_epi_fac (P.split a)) ((GrMod.eval 𝒜 _ a).map_epi f)
    obtain ⟨p, r, e, l, h⟩ := exists_odd_retraction (kernel.ι (P.p a ≫ f.app a)) fun c => let ⟨s, _, h⟩ := P.exists_end const a c
      ⟨_, kernel.lift_ι _ _ (by rw [Category.assoc, ← reassoc_of% h, f.comm, reassoc_of% kernel.condition (P.p a ≫ f.app a), zero_comp])⟩
    obtain ⟨i, x⟩ : ∃ i, (P.p a ≫ f.app a) ≫ i = 𝟙 _ - p ≫ kernel.ι _ := ⟨_, Abelian.comp_epiDesc _ _ (by simp [reassoc_of% r])⟩
    exact ⟨i, (cancel_epi (P.p a ≫ f.app a)).1 (by rw [← Category.assoc, x]; simp), 1 - e,
      l.of fun g q => by rw [smul_sub, q]; congr 1; ext; simp [Matrix.one_apply], by simpa [h] using x⟩
  choose i r e l h using key
  refine ⟨P.ι, fun a => i a ≫ P.p a ≫ P.i a, fun a => P.p a ≫ f.app a, by simp [reassoc_of% P.split, r], fun a => ?_, fun m => ?_⟩
  · obtain ⟨g, k, x⟩ := P.lies a
    exact ⟨_, lies_mul k (l a), by simp only [← mat_comp, ← h, ← x, Category.assoc]⟩
  · rw [Category.assoc, Category.assoc, ← reassoc_of% P.act m, f.comm, reassoc_of% r]

end Presentation

theorem Over.presentation {ρ : B →+* K} (const : ∀ c : K, ∃ s ∈ 𝒜 0, ρ s = ev c) {M} (h : Over (ambientMod 𝒜 ρ) M) : Nonempty (Presentation ρ M) := by
  induction h with
  | base => exact ⟨Unit, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => Category.id_comp _, fun _ => ⟨1, .of_fixed fun g => by ext; simp, (Category.id_comp _).trans mat_one.symm⟩,
      fun m => (GrMod.mk'_act m).trans ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  | twist g _ ih => obtain ⟨P⟩ := ih; exact ⟨P.ι, fun _ => P.i _, fun _ => P.p _, fun _ => P.split _, fun _ => P.lies _, fun m => P.act (by simpa)⟩
  | sum _ _ p q => exact p.some.sum q.some
  | sub f _ _ p => exact p.some.sub const f
  | quot f _ _ p => exact p.some.quot const f

end FormsAsCovers.Rate
