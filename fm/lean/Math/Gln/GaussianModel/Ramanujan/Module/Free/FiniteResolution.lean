import Gln.GaussianModel.Ramanujan.Variety.Koszul.FiniteModuleProducts
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ProjectiveSpace
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Vanishing
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.ProjectiveDimension

noncomputable section
namespace RamanujanBound.Free
open CategoryTheory Variety Variety.Mod Function Filter RegularLocal

theorem hasProjectiveDimensionLE_mvPolynomial (k σ : Type) [Field k] [Finite σ] (M : ModuleCat.{0} (MvPolynomial σ k)) : HasProjectiveDimensionLE M (Nat.card σ) := by
  refine hasProjectiveDimensionLE_of_finite (fun M _ _ _ => (ModuleCat.hasProjectiveDimensionLE_iff_forall_primeSpectrum _ _).2 fun p =>
    RegularLocal.hasProjectiveDimensionLE ?_ _) _
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.1]
  exact (Ideal.height_le_ringKrullDim_of_ne_top p.2.ne_top).trans (by rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]; simp)

section
variable {k : Type} [CommRing k] {X : Variety k} {K F V : X.Mod} {D D' : Set X.G}

structure Short (f : K ⟶ F) (g : F ⟶ V) : Prop where
  inj : Injective f.hom
  exact : Function.Exact f.hom g.hom
  surj : Surjective g.hom

theorem Short.ker {g : F ⟶ V} (h : Surjective g.hom) : Short (F.incl g.hom.ker) g := ⟨Subtype.val_injective, g.hom.exact_subtype_ker_map, h⟩

theorem Short.coker {f : K ⟶ F} (h : Injective f.hom) : Short f (F.toQuot f.hom.range) :=
  ⟨h, f.hom.exact_map_mkQ_range, Submodule.mkQ_surjective _⟩

structure Closed (P : X.Mod → Prop) : Prop where
  retract {V F : X.Mod} : Retract V F → P F → P V
  quot {K F V : X.Mod} {f : K ⟶ F} {g : F ⟶ V} : Short f g → P K → P F → P V
  null₁ {K F V : X.Mod} {f : K ⟶ F} {g : F ⟶ V} : Short f g → X.Null K → (P F ↔ P V)
  null₃ {K F V : X.Mod} {f : K ⟶ F} {g : F ⟶ V} : Short f g → X.Null V → (P K ↔ P F)

theorem short_image (f : F ⟶ V) : Short (F.incl f.hom.ker) (toImage f) :=
  ⟨Subtype.val_injective, fun m => Subtype.ext_iff.trans (f.hom.exact_subtype_ker_map m), toImage_surjective f⟩

theorem short_sub (S : Submodule X.A V) [V.Homog S] : Short (V.incl S) (V.toQuot S) :=
  ⟨Subtype.val_injective, LinearMap.exact_subtype_mkQ S, S.mkQ_surjective⟩

def Reach (D : Set X.G) (V : X.Mod) : Prop := ∀ P, Closed P → (∀ (ι : Type) (d : ι → X.G), (∀ i, d i ∈ D) → P (X.free d)) → P V

theorem Reach.mono (h : Reach D V) (l : D ⊆ D') : Reach D' V := fun P c f => h P c fun ι d m => f ι d fun i => l (m i)

theorem Reach.of_ker {ι : Type} {d : ι → X.G} (hd : ∀ i, d i ∈ D) {f : X.free d ⟶ V} (n : X.Null (V ⧸ f.hom.range)) (h : Reach D (ker f)) :
    Reach D V := fun P c u => (c.null₃ (short_sub f.hom.range) n).1 (c.quot (short_image f) (h P c u) (u ι d hd))

theorem Reach.of_iso (f : F ⟶ V) (n : X.Null f.hom.ker) (n' : X.Null (V ⧸ f.hom.range)) (h : Reach D V) : Reach D F := fun P c u =>
  (c.null₁ (short_image f) n).2 ((c.null₃ (short_sub f.hom.range) n').2 (h P c u))

def retractOfProjective [Module.Projective X.A V] (f : F ⟶ V) (h : Surjective f.hom) : Retract V F :=
  have s := Module.projective_lifting_property f.hom .id h
  ⟨homOfParts (fun g => .mk' (fun m => ⟨F.proj g (s.choose m), F.proj_mem ..⟩) fun _ _ => by simp) fun g _ a ha m => by
    simp [F.proj_add_smul ha], f, hom_ext' fun g m hm => by
    change f (homOfParts _ _ m) = m
    rw [homOfParts_apply _ _ hm]
    exact (proj_hom f g _).symm.trans (congr(V.proj g ($s.choose_spec m)).trans (V.proj_of_mem hm))⟩

variable (V D) in
def cover : X.free (fun i : Σ g : D, V.deg g => -i.1.1) ⟶ V :=
  ⟨Finsupp.linearCombination X.A fun i => i.2.1, fun {g c} h => Submodule.sum_mem _ fun i _ =>
    V.smul_mem' (Submodule.mem_iInf _ |>.1 h i) i.2.2 (neg_add_cancel_right ..)⟩

theorem le_range_cover : V.spanDeg D ≤ (cover V D).hom.range :=
  spanDeg_le.2 fun g hg m hm => ⟨.single ⟨⟨g, hg⟩, m, hm⟩ 1, by simp [cover]⟩

theorem exists_reach (Q : X.Mod → Prop) (s : Set X.G → Prop) (hs : ∀ D D', s D → s D' → s (D ∪ D'))
    (step : ∀ V, Q V → ∃ (ι : Type) (d : ι → X.G) (f : X.free d ⟶ V), s (.range d) ∧ Surjective f.hom ∧ Q (ker f)) (n : ℕ) (V : X.Mod) (q : Q V)
    (h : ProjectiveDimensionAtMost X.A V n) : ∃ D, s D ∧ Reach D V := by
  induction n generalizing V <;> obtain ⟨ι, d, f, hd, o, q'⟩ := step V q
  case zero =>
    have := projectiveDimensionAtMost_zero_iff.1 h
    exact ⟨_, hd, fun P c u => c.retract (retractOfProjective f o) (u ι d Set.mem_range_self)⟩
  case succ n ih =>
    obtain ⟨D, hD, e⟩ := ih _ q' ((projectiveDimensionAtMost_succ_iff (Short.ker o).inj (Short.ker o).exact o).1 h)
    have : Subsingleton (V ⧸ f.hom.range) := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 o)
    exact ⟨_, hs _ _ hd hD, .of_ker (f := f) (fun i => .inl ⟨i, rfl⟩) .of_subsingleton (e.mono Set.subset_union_right)⟩

end

variable {k σ : Type} [Field k] [Finite σ]

theorem reach_univ (V : (space k σ).Mod) : Reach .univ V := by
  obtain ⟨D, -, h⟩ := exists_reach (fun _ => True) (fun _ => True) (by simp) (fun V _ => ⟨_, _, cover V .univ, trivial,
    V.induction (P := (· ∈ (cover V .univ).hom.range)) (fun g _ h => le_range_cover (mem_spanDeg h trivial)) fun _ _ => add_mem, trivial⟩)
    _ V trivial (hasProjectiveDimensionLE_mvPolynomial k σ _)
  exact h.mono (Set.subset_univ _)

theorem irr_space : (space k σ).irr = .span (.range (MvPolynomial.X (R := k))) :=
  show ∏ _ : Unit, Ideal.span (MvPolynomial.X (R := k) (σ := σ) '' .univ) = .span (.range MvPolynomial.X) by simp

variable (k σ) in
abbrev coordinates : (space k σ).System σ := 
  ⟨(1 : ℤ), MvPolynomial.X, MvPolynomial.isWeightedHomogeneous_X k fun _ => (1 : ℤ), irr_space.le.trans Ideal.le_radical⟩

theorem space_deg_neg {g : ℤ} (l : g < 0) {x} (h : x ∈ (space k σ).deg g) : x = 0 :=
  MvPolynomial.ext _ _ fun d => by_contra fun n => l.not_ge (h n ▸ Finset.sum_nonneg fun i _ => by simp)

variable [Nonempty σ]

theorem ample_one : (space k σ).Ample (coordinates k σ).deg := fun x (g : ℤ) => by
  obtain ⟨i, hi⟩ : ∃ i, (coordinates k σ).val i ∉ x.ideal := by
    by_contra! h
    exact x.relevant (irr_space.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 h)))
  filter_upwards [eventually_ge_atTop (-g).toNat] with n hn
  refine ⟨(coordinates k σ).val i ^ (g + n).toNat, ?_, mt (x.isPrime.mem_of_pow_mem _) hi⟩
  exact (space k σ).O.mem_of_eq ((space k σ).pow_mem ((coordinates k σ).mem i) _) (show (g + n).toNat • (1 : ℤ) = g + n • (1 : ℤ) by simp; omega)

theorem reach_finite (V : (space k σ).Mod) (h : ∀ᶠ n : ℤ in atTop, ∀ i, (V.H (i + 1)).deg n = ⊥) : ∃ D : Set ℤ, D.Finite ∧ Reach D V := by
  have := Fintype.ofFinite σ
  let Q (V : (space k σ).Mod) := (∀ᶠ n : ℤ in atTop, V.Good n) ∧ ∀ᶠ n : ℤ in atBot, ∀ m ∈ V.deg n, m = 0
  have step (V : (space k σ).Mod) (h : ∀ᶠ n : ℤ in atTop, V.Good n) (a : ℤ) : ∃ (ι : Type) (d : ι → ℤ) (f : (space k σ).free d ⟶ V),
      (Set.range d).Finite ∧ (∀ n ≥ a, ∀ m ∈ V.deg n, m ∈ f.hom.range) ∧ (space k σ).Null (V ⧸ f.hom.range) ∧ Q (ker f) := by
    obtain ⟨g, hg⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop a))
    have reg : V.Regular (coordinates k σ).deg g := fun n => (hg (g + n • (1 : ℤ)) (by simp)).1
    have ag := (hg g le_rfl).2
    let b : ℤ := g + Fintype.card σ
    let I : Set ℤ := .Icc a b
    have le : V.spanDeg {g + Fintype.card σ • (1 : ℤ)} ≤ (cover V I).hom.range :=
      (spanDeg_mono (Set.singleton_subset_iff.2 (show g + Fintype.card σ • (1 : ℤ) ∈ I by simp [I, b]; omega))).trans le_range_cover
    have onto (n : ℤ) (l : n ≥ a) (m) (hm : m ∈ V.deg n) : m ∈ (cover V I).hom.range := by
      obtain c | c := le_total n b
      · exact le_range_cover (mem_spanDeg hm ⟨l, c⟩)
      · exact le (reg.mem_spanDeg (n := (n - g).toNat) (Nat.le_succ _) (by omega)
          (V.mem_of_eq hm (show n = g + (n - g).toNat • (1 : ℤ) by simp; omega)))
    have null := (reg.null_quot ample_one (Nat.le_succ _)).of_surjective _ (Submodule.factor_surjective le)
    refine ⟨_, _, cover V I, (Set.finite_Icc a b).neg.subset (Set.range_subset_iff.2 fun i => (Set.neg_mem_neg (α := ℤ)).2 i.1.2), onto, null, ?_, ?_⟩
    · filter_upwards [h, eventually_ge_atTop b] with n h l
      refine good_ker _ null (good_free.2 ?_) h (onto n (by omega))
      rintro ⟨⟨c : ℤ, -, e : c ≤ b⟩, _⟩
      exact space_good k σ (show _ < n + -c by have := Nat.card_pos (α := σ); omega)
    · filter_upwards [eventually_lt_atBot a] with n l m hm
      exact Subtype.ext (Finsupp.ext fun i => space_deg_neg (Int.sub_neg_of_lt (l.trans_le i.1.2.1))
        (by have := (Submodule.mem_iInf _).1 (show m.1 ∈ ((space k σ).free _).deg n from hm) i; exact this))
  obtain ⟨ι, d, f, hd, -, n, q⟩ := step (V.H 0) (h.mono fun _ => good_H.2) 0
  obtain ⟨D, hD, e⟩ := exists_reach Q Set.Finite (fun _ _ => Set.Finite.union) (fun V q => by
    obtain ⟨a, ha⟩ := eventually_atBot.1 q.2
    obtain ⟨ι, d, f, hd, o, -, q⟩ := step V q.1 a
    exact ⟨ι, d, f, hd, (surjective_iff f).2 fun (g : ℤ) m hm => (le_total a g).elim (o g · m hm) fun l => ⟨0, by simp [ha g l m hm]⟩, q⟩)
    _ _ q (hasProjectiveDimensionLE_mvPolynomial k σ _)
  exact ⟨_, hd.union hD, .of_iso V.toH (null_ker_toH _ V) (null_coker_toH _ V) (.of_ker (fun i => .inl ⟨i, rfl⟩) n (e.mono Set.subset_union_right))⟩

end RamanujanBound.Free
