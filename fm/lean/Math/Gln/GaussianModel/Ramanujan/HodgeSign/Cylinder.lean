import Gln.GaussianModel.Ramanujan.HodgeSign.Product
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Universal
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

namespace RamanujanBound.Sign

open Function Variety Covering Test TensorProduct

variable {k : Type} [Field k] {X Y : Variety k} {σ : Type} [Fintype σ]

variable (X σ) in
structure Cylinder where
  V : Variety k
  [projective : V.Projective]
  π : Map V X
  [linear : π.Linear]
  T : V.System (Option σ)
  free : (Params.single T).Free π.alg
  lift {Y : Variety k} (f : Map Y X) [f.Linear] (S : Y.System (Option σ)) :
    ∃ g : Map Y V, g.Linear ∧ π.comp g = f ∧ g.deg T.deg = S.deg ∧ ∀ s, g.ring (T.val s) = S.val s
  degrees (g : V.G) : ∃ (a : X.G) (n : ℤ), π.deg a + n • T.deg = g
  dim : V.dim = X.dim + Fintype.card σ
  dim_le (x : V.Point) : x.dim ≤ (π.pt x).dim + Fintype.card σ

attribute [instance] Cylinder.projective Cylinder.linear

instance [X.Projective] [Nonempty X.Point] : Nonempty (Cylinder X σ) := by
  have dim : (space k (Option σ)).dim = Fintype.card σ := by simp [dim_space]
  refine ⟨{
    V := X.prod (space k (Option σ)), π := X.fst _, T := (System.coordinates k _).pullback (X.snd _)
    free := ⟨fun R _ _ φ a b => ?_, fun φ ψ e a b => ?_⟩, lift := fun f _ S => ⟨f.pair S.map, inferInstance, Map.fst_pair .., ?_, fun s => ?_⟩
    degrees := fun g => ⟨g.1, g.2, Prod.ext (show g.1 + (show ℤ from g.2) • 0 = _ by simp) (show 0 + (show ℤ from g.2) * 1 = _ by simp)⟩
    dim := by rw [dim_prod, dim], dim_le := fun x => (dim_le_pt_prod _ _ x).trans (Nat.add_le_add_left (dim ▸ Point.dim_le _) _) }⟩
  · let e : MvPolynomial (Option σ) k →ₐ[k] R := MvPolynomial.aeval (·.elim (a ()) b)
    have r s := (Algebra.TensorProduct.productMap_right_apply φ e (.X s)).trans (MvPolynomial.aeval_X ..)
    exact ⟨Algebra.TensorProduct.productMap φ e, Algebra.TensorProduct.productMap_left_apply φ e, fun _ => r none, fun v => r (some v)⟩
  · exact DFunLike.congr_fun (Algebra.TensorProduct.ext (AlgHom.ext e) (MvPolynomial.algHom_ext (Option.rec (a ()) b)))
  · exact (congrArg (Map.deg · (1 : ℤ)) (Map.snd_pair f S.map)).trans (one_zsmul S.deg)
  · exact (congrArg (Map.ring · (.X s : MvPolynomial _ k)) (Map.snd_pair f S.map)).trans (MvPolynomial.aeval_X S.val s)

theorem system_notMem {τ : Type} (S : X.System τ) (x : X.Point) : ∃ s, S.val s ∉ x.ideal := (irr_le_radical_span S.form).1 S.irr_le x

variable (X σ) in
@[simps] def origin : X.System (Option σ) := ⟨0, (·.elim 1 0), Option.rec X.one_mem fun _ => zero_mem _, fun a _ =>
  mul_one a ▸ Ideal.mul_mem_left _ a (Ideal.le_radical (Ideal.subset_span (Set.mem_range_self (f := (·.elim (1 : X.A) 0)) (none : Option σ))))⟩

namespace Cylinder

variable (Q : Cylinder X σ)

instance [IsDomain X.A] : IsDomain Q.V.A := Q.free.isDomain

theorem generated : Q.V.Generated Q.T.deg := .of_forms Q.T.mem Q.T.irr_le

theorem ext {f g : Map Y Q.V} [f.Linear] [g.Linear] (e : Q.π.comp f = Q.π.comp g) (d : f.deg Q.T.deg = g.deg Q.T.deg)
    (r : ∀ s, f.ring (Q.T.val s) = g.ring (Q.T.val s)) : f = g := by
  ext a
  · exact Q.free.ext f.alg g.alg (fun x => congr($(e).ring x)) (fun _ => r _) (fun _ => r _) a
  · obtain ⟨a, n, rfl⟩ := Q.degrees a
    simpa [d] using congr($(e).deg a)

theorem exists_slice : ∃ g : Map X Q.V, g.Linear ∧ Q.π.comp g = .id X ∧ g.deg Q.T.deg = 0 ∧ ∀ s, g.ring (Q.T.val s) = s.elim 1 0 :=
  Q.lift (.id X) (origin X σ)

noncomputable def slice : Map X Q.V := Q.exists_slice.choose

instance : Q.slice.Linear := Q.exists_slice.choose_spec.1

theorem comp_slice : Q.π.comp Q.slice = .id X := Q.exists_slice.choose_spec.2.1

@[simp] theorem slice_deg : Q.slice.deg Q.T.deg = 0 := Q.exists_slice.choose_spec.2.2.1

@[simp] theorem slice_val (s) : Q.slice.ring (Q.T.val s) = s.elim 1 0 := Q.exists_slice.choose_spec.2.2.2 s

@[simp] theorem slice_ring (a) : Q.slice.ring (Q.π.ring a) = a := congr($(Q.comp_slice).ring a)

@[simp] theorem slice_base (g) : Q.slice.deg (Q.π.deg g) = g := congr($(Q.comp_slice).deg g)

theorem exists_shift (u : k) : ∃ g : Map Q.V Q.V, g.Linear ∧ Q.π.comp g = Q.π ∧ g.deg Q.T.deg = Q.T.deg ∧
    ∀ s, g.ring (Q.T.val s) = Q.T.val s + s.elim 0 (fun _ => u) • Q.T.val none := by
  refine Q.lift Q.π ⟨Q.T.deg, _, fun s => add_mem (Q.T.mem s) (Submodule.smul_mem _ _ (Q.T.mem none)),
    Q.T.irr_le.trans (Ideal.radical_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun s => ?_)))⟩
  refine (Submodule.add_mem_iff_left _ (Submodule.smul_of_tower_mem _ (s.elim 0 fun _ => u) (x := Q.T.val none) ?_)).1 (Ideal.subset_span ⟨s, rfl⟩)
  exact Ideal.subset_span ⟨none, by simp⟩

noncomputable def shift (u : k) : Map Q.V Q.V := (Q.exists_shift u).choose

instance (u : k) : (Q.shift u).Linear := (Q.exists_shift u).choose_spec.1

theorem comp_shift (u : k) : Q.π.comp (Q.shift u) = Q.π := (Q.exists_shift u).choose_spec.2.1

@[simp] theorem shift_deg (u : k) (g) : (Q.shift u).deg g = g := by
  obtain ⟨a, n, rfl⟩ := Q.degrees g
  rw [map_add, map_zsmul]
  exact congr($(Q.comp_shift u).deg a + n • $((Q.exists_shift u).choose_spec.2.2.1))

theorem shift_val (u : k) (s) : (Q.shift u).ring (Q.T.val s) = Q.T.val s + s.elim 0 (fun _ => u) • Q.T.val none :=
  (Q.exists_shift u).choose_spec.2.2.2 s

theorem shift_comp {u v : k} (h : u + v = 0) : (Q.shift u).comp (Q.shift v) = .id _ := by
  refine Q.ext ((congrArg (Map.comp · (Q.shift v)) (Q.comp_shift u)).trans (Q.comp_shift v)) (by simp) fun s => ?_
  rw [Map.comp_ring, RingHom.comp_apply, shift_val, ← Map.alg_apply, map_add, map_smul]
  cases s <;> simp [shift_val, eq_neg_of_add_eq_zero_left h]

instance (u : k) : (Q.shift u).Onto where
  deg_bijective := by convert bijective_id; exact funext (Q.shift_deg u)
  surjective a := ⟨_, congr($(Q.shift_comp (neg_add_cancel u)).ring a)⟩
  le_irr := (Ideal.map_mono (Q.shift (-u)).irr_le).trans <| (Ideal.map_radical_le _).trans <| by
    rw [Ideal.map_map, ← Map.comp_ring, Q.shift_comp (neg_add_cancel u)]; simp

theorem shift_eq {u v : k} {x : Q.V.Point} [Nonempty σ] (hu : ∀ s : σ, Q.T.val s ∈ ((Q.shift u).pt x).ideal)
    (hv : ∀ s : σ, Q.T.val s ∈ ((Q.shift v).pt x).ideal) : u = v := by
  obtain ⟨_ | s, n⟩ := system_notMem Q.T ((Q.shift u).pt x)
  swap; · exact (n (hu s)).elim
  simp only [Map.mem_pt _ (Q.T.mem _), shift_val] at hu hv n
  obtain ⟨s⟩ := ‹Nonempty σ›
  by_contra ne
  exact n (by simpa [← sub_smul, sub_ne_zero.2 ne] using x.ideal.smul_of_tower_mem (u - v)⁻¹ (sub_mem (hu s) (hv s)))

theorem mem_pt (x : Q.V.Point) (a : X.A) : a ∈ (Q.π.pt x).ideal ↔ Q.π.ring a ∈ x.ideal :=
  ⟨fun h => core_le (I := x.ideal.comap Q.π.ring) h, fun h => X.O.mem_of_proj_mem fun g => (Q.π.mem_pt (X.O.proj_mem g a)).2 <| by
    rw [← X.O.proj_comm Q.V.O Q.π.ring (LeftInverse.injective Q.slice_base) fun _ _ => Q.π.map_mem]; exact Q.V.O.proj_mem_of_mem h _⟩

theorem mem_cone {x : Q.V.Point} {g : X.G} {n : ℤ} (h : g ∈ (Q.π.pt x).cone) (l : 0 ≤ n) : Q.π.deg g + n • Q.T.deg ∈ x.cone := by
  lift n to ℕ using l
  simpa using add_mem (Q.π.mem_cone h) (nsmul_mem (Q.generated x) n)

theorem ample {h : X.G} (a : X.Ample h) {r : ℕ} (ne : r ≠ 0) : Q.V.Ample (Q.π.deg h + r • Q.T.deg) := fun x g => by
  obtain ⟨g, i, rfl⟩ := Q.degrees g
  filter_upwards [a (Q.π.pt x) g, Filter.eventually_ge_atTop i.natAbs] with n m l
  have : n ≤ n * r := Nat.le_mul_of_pos_right _ (by omega)
  convert Q.mem_cone m (n := i + (n * r : ℕ)) (by omega) using 1
  simp only [map_add, map_nsmul]; module

theorem ampleAt {h : X.G} {x : Q.V.Point} (a : AmpleAt h (Q.π.pt x)) (free : X.Generated h) : AmpleAt (Q.π.deg h + Q.T.deg) x := fun g => by
  obtain ⟨g, i, rfl⟩ := Q.degrees g
  obtain ⟨n, m⟩ := a g
  obtain ⟨j, l⟩ : ∃ j : ℕ, 0 ≤ i + n + j := ⟨i.natAbs, by omega⟩
  refine ⟨n + j, ?_⟩
  convert Q.mem_cone (add_mem m (nsmul_mem (free _) j)) l using 1
  simp only [map_add, map_nsmul]; module

theorem lifts {x : Q.V.Point} {I : Ideal X.A} (h : Lifts k (Q.π.pt x).ideal I) : Lifts k x.ideal (I.map Q.π.ring) := by
  intro B _ _ N hN φ unit kill
  obtain ⟨ψ, z, e⟩ := h B N hN (φ.comp Q.π.alg) (fun a n => unit _ (mt (Q.mem_pt x a).2 n)) fun a m => kill _ (Ideal.mem_map_of_mem _ m)
  choose up hup using fun s => Ideal.Quotient.mk_surjective (φ (Q.T.val s))
  obtain ⟨χ, a, b, c⟩ := Q.free.lift B ψ (fun _ => up none) fun s => up s
  exact ⟨χ, Ideal.map_le_iff_le_comap (K := RingHom.ker χ).2 fun t m => (a t).trans (z t m), Q.free.ext ((Ideal.Quotient.mkₐ k N).comp χ) φ
    (fun t => (congrArg _ (a t)).trans (e t)) (fun j => (congrArg _ (b j)).trans (hup _)) fun s => (congrArg _ (c s)).trans (hup _)⟩

instance {Γ : Type} [Group Γ] (C : X.Covering Γ) [h : C.Smooth] : (C.comap Q.π).Smooth :=
  ⟨fun x z => isSmoothAt_iff_lifts.2 (Ideal.map_bot (f := Q.π.ring) ▸ Q.lifts (isSmoothAt_iff_lifts.1 (h.out _ ((C.hom Q.π).mem_Z.1 z))))⟩

theorem lifts_universal {x : Q.V.Point} (S : X.System (Option σ)) (h : Algebra.IsSmoothAt k (Q.π.pt x).ideal) :
    Lifts k x.ideal (.span {∑ s, Q.π.ring (S.val s) * Q.T.val s}) := by
  classical
  intro B _ _ N hN φ unit kill
  have unit a n := unit _ (mt (Q.mem_pt x a).2 n)
  obtain ⟨ψ, -, e⟩ := isSmoothAt_iff_lifts.1 h B N hN (φ.comp Q.π.alg) unit (by simp)
  obtain ⟨up, hup, z⟩ : ∃ up : Option σ → B, (∀ s, Ideal.Quotient.mk N (up s) = φ (Q.T.val s)) ∧ ∑ s, ψ (S.val s) * up s = 0 := by
    choose up hup using fun s => Ideal.Quotient.mk_surjective (φ (Q.T.val s))
    obtain ⟨s, n⟩ := system_notMem S (Q.π.pt x)
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.1 (isUnit_of_mk hN (e (S.val s) ▸ unit _ n))
    have kill : ∑ s, φ (Q.π.ring (S.val s)) * φ (Q.T.val s) = 0 := by simpa using kill _ (Ideal.mem_span_singleton_self _)
    refine ⟨fun t => up t - if t = s then c * ∑ s, ψ (S.val s) * up s else 0, fun t => ?_, ?_⟩
    · by_cases h : t = s <;> simp [h, hup, e, kill, -Fintype.sum_option]
    · simp [mul_sub, ← mul_assoc, hc, -Fintype.sum_option]
  obtain ⟨χ, a, b, c⟩ := Q.free.lift B ψ (fun _ => up none) fun s => up s
  have b : ∀ s, χ (Q.T.val s) = up s := Option.rec (b ()) c
  refine ⟨χ, (Ideal.span_singleton_le_iff_mem (RingHom.ker χ)).2 ?_, Q.free.ext ((Ideal.Quotient.mkₐ k N).comp χ) φ
    (fun t => (congrArg _ (a t)).trans (e t)) (by simp [b, hup]) (by simp [b, hup])⟩
  simp only [RingHom.mem_ker, map_sum, map_mul, ← Map.alg_apply, a, b, z]

theorem exists_level (z : X.Point) (S : Finset σ) : ∃ x : Q.V.Point, x.ideal = z.ideal.map Q.π.ring ⊔ .span ((Q.T.val ∘ some) '' S) ∧
    x ≤ Q.slice.pt z ∧ ∀ s ∉ S, Q.T.val s ∉ x.ideal := by
  classical
  set I := z.ideal.map Q.π.ring ⊔ .span ((Q.T.val ∘ some) '' S)
  have : Q.V.Homog (.span ((Q.T.val ∘ some) '' S)) := Q.V.homog_span (Set.forall_mem_image.2 fun _ _ => ⟨_, Q.T.mem _⟩)
  have le : I ≤ (Q.slice.pt z).ideal := le_core.2 (sup_le (Ideal.map_le_iff_le_comap.2 fun a m => by simpa)
    (Ideal.span_le.2 (Set.image_subset_iff.2 fun s _ => by simp)))
  obtain ⟨ψ, a, b, c⟩ := Q.free.lift (MvPolynomial (Option σ) (X.A ⧸ z.ideal)) (IsScalarTower.toAlgHom ..) (fun _ => .X none)
    fun s => if s ∈ S then 0 else .X s
  replace a t : ψ (Q.π.ring t) = .C (Ideal.Quotient.mk _ t) := a t
  replace b := b ()
  dsimp only at b c
  have ker : I = RingHom.ker ψ := by
    refine le_antisymm (sup_le (Ideal.map_le_iff_le_comap.2 fun t m => by simp [a, Ideal.Quotient.eq_zero_iff_mem.2 m])
      (Ideal.span_le.2 (Set.image_subset_iff.2 fun s (m : s ∈ S) => by simp [c, m]))) fun t (m : ψ t = 0) => ?_
    let χ := MvPolynomial.aevalTower (Ideal.quotientMapₐ I Q.π.alg (Ideal.map_le_iff_le_comap.1 le_sup_left : z.ideal ≤ I.comap Q.π.ring))
      fun s => Ideal.Quotient.mk I (Q.T.val s)
    have := Q.free.ext (Ideal.Quotient.mkₐ k I) (χ.comp ψ) (fun _ => by simp [a, χ]; rfl) (by simp [b, χ]) (fun s => ?_) t
    · simpa [m, Ideal.Quotient.eq_zero_iff_mem] using this
    · by_cases m : s ∈ S <;> simp [c, m, χ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨s, m, rfl⟩)
  have : I.IsPrime := ker ▸ RingHom.ker_isPrime ψ
  exact ⟨⟨I, fun h => (Q.slice.pt z).relevant (h.trans le)⟩, rfl, le, fun s n m => by simpa [c, n] using ker.le m⟩

noncomputable def level (z : X.Point) (S : Finset σ) : Q.V.Point := (Q.exists_level z S).choose

variable (z : X.Point) (S : Finset σ)

theorem level_ideal : (Q.level z S).ideal = z.ideal.map Q.π.ring ⊔ .span ((Q.T.val ∘ some) '' S) := (Q.exists_level z S).choose_spec.1

theorem level_le : Q.level z S ≤ Q.slice.pt z := (Q.exists_level z S).choose_spec.2.1

theorem notMem_level {s : σ} (n : s ∉ S) : Q.T.val s ∉ (Q.level z S).ideal := (Q.exists_level z S).choose_spec.2.2 s n

@[simp] theorem pt_slice : Q.π.pt (Q.slice.pt z) = z := by rw [← Map.pt_comp, comp_slice, Map.pt_id]

@[simp] theorem pt_level : Q.π.pt (Q.level z S) = z :=
  ((Q.π.pt_mono (Q.level_le z S)).trans (Q.pt_slice z).le).antisymm (Q.π.le_pt.2 (Q.level_ideal z S ▸ le_sup_left))

theorem level_cons {s : σ} (n : s ∉ S) : (Q.level z (.cons s S n)).ideal = (Q.level z S).ideal ⊔ .span {Q.T.val s} := by
  rw [level_ideal, level_ideal, Finset.coe_cons, Set.image_insert_eq, Ideal.span_insert, sup_assoc, sup_comm (Ideal.span _)]; rfl

theorem level_strictMono : StrictMono (Q.level z) := Finset.strictMono_iff_forall_lt_cons.2 fun S s n =>
  show (Q.level z S).ideal < (Q.level z _).ideal by simpa only [level_cons, left_lt_sup, Ideal.span_singleton_le_iff_mem] using Q.notMem_level z S n

theorem level_dim [X.Projective] : Q.level z .univ = Q.slice.pt z ∧ (Q.level z ∅).dim = z.dim + Fintype.card σ := by
  have (S : Finset σ) : (Q.level z S).dim + S.card ≤ (Q.level z ∅).dim := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons s S n ih => have := Point.dim_lt (Q.level_strictMono z (Finset.ssubset_cons n)); rw [Finset.card_cons]; omega
  have h₁ := this .univ
  have h₂ := Q.dim_le (Q.level z ∅)
  have := (Map.Immersion.of_section Q.comp_slice).dim_pt z
  have := Point.dim_anti (Q.level_le z .univ)
  simp only [pt_level, Finset.card_univ] at h₁ h₂
  exact ⟨Point.eq_of_dim_le (Q.level_le ..) (by omega), by omega⟩

end Cylinder

end RamanujanBound.Sign
