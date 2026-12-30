import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Pullback
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.ReesUniformKoszul
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

noncomputable section
namespace RamanujanBound.Variety.Lefschetz₂
open Filter Function
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} (f : Map Y X) {x : X.Point}

section
variable {N : Type} [AddCommGroup N] [Module Y.A N] {S : Submodule Y.A N} {m : N}

def above (x : X.Point) (S : Submodule Y.A N) : Submodule Y.A N where
  carrier := {m | ∃ s : X.Form, s.val ∉ x.ideal ∧ f.ring s.val • m ∈ S}
  zero_mem' := ⟨1, x.ideal.one_notMem, by simp⟩
  add_mem' := fun ⟨a, h, e⟩ ⟨b, h', e'⟩ => ⟨a * b, x.isPrime.mul_notMem h h', by
    rw [Form.val_mul, map_mul, smul_add, mul_smul, mul_smul, smul_comm (f.ring a.val)]; exact add_mem (S.smul_mem _ e) (S.smul_mem _ e')⟩
  smul_mem' c _ := fun ⟨a, h, e⟩ => ⟨a, h, by rw [smul_comm]; exact S.smul_mem _ e⟩

variable {f}

theorem above_mono {T : Submodule Y.A N} (h : S ≤ T) : above f x S ≤ above f x T := fun _ ⟨s, a, b⟩ => ⟨s, a, h b⟩

theorem exists_common {ι : Type} [Fintype ι] {m : ι → N} (h : ∀ i, m i ∈ above f x S) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ i, f.ring s.val • m i ∈ S := by
  classical
  choose s a b using h
  exact ⟨∏ i, s i, by simpa [x.isPrime.prod_mem_iff], fun i => by
    simpa [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul] using S.smul_mem _ (b i)⟩

end

variable {N : Y.Mod} (I : Ideal X.A) [X.Homog I]

theorem ideal_induction {d : Y.G} {m : N} (hm : m ∈ N.deg d) (h : m ∈ (I.map f.ring • ⊤ : Submodule Y.A N)) (T : AddSubmonoid N)
    (H : ∀ s : X.Form, s.val ∈ I → ∀ v ∈ N.deg (d - f.deg s.deg), f.ring s.val • v ∈ T) : m ∈ T := by
  let K : Ideal Y.A :=
    { carrier := {a | ∀ v, N.proj d (a • v) ∈ T}
      zero_mem' := by simp
      add_mem' a b v := by simpa [add_smul] using add_mem (a v) (b v)
      smul_mem' c a h v := by simpa [smul_smul, mul_comm] using h (c • v) }
  have : I.map f.ring ≤ K := Ideal.map_le_iff_le_comap.2 <| le_of_forms fun s hs v =>
    N.proj_smul (f.map_mem s.mem) d v ▸ H s hs _ (N.proj_mem _ v)
  exact N.proj_of_mem hm ▸ Submodule.smul_induction_on (p := (N.proj d · ∈ T)) h (fun a ha v _ => this ha v) fun _ _ a b => by simpa using add_mem a b

variable (N) in
structure Descends (g : Y.G) : Prop where
  inj (n : ℕ) (x : X.Point) (d : X.G) : ∀ m ∈ N.deg (f.deg d + g), (∀ y : Y.Point, m ∈ y.near (I.map f.ring ^ n • ⊤)) →
    m ∈ above f x (I.map f.ring ^ n • ⊤)
  surj (n : ℕ) (x : X.Point) : ∀ u ∈ ((N.modIdeal (I.map f.ring ^ n)).H 0).deg g, u ∈ above f x (Y.toH _).range

private theorem descend {P : ℕ → Prop} {b₀ : ℕ} (h : ∀ᶠ b in atTop, P b) (step : ∀ b ≥ b₀, P (b + 1) → P b) (b) (l : b₀ ≤ b) : P b :=
  let ⟨_, o, p⟩ := ((eventually_ge_atTop b).and h).exists
  Nat.decreasingInduction' (fun i _ o => step i (l.trans o)) o p

theorem exists_lift {S : Submodule Y.A N} [N.Homog S] {g : Y.G} {u} (hu : u ∈ ((N.quot S).H 0).deg g) (h : u ∈ (Y.toH _).range) :
    ∃ m ∈ N.deg g, Y.toH _ (Submodule.Quotient.mk m) = u := by
  obtain ⟨_, ⟨m, hm, rfl⟩, e⟩ := Mod.exists_preimage (N.quot S).toH hu h
  exact ⟨m, hm, e⟩

variable [X.Projective]

variable {f I} in
theorem Descends.exists_formal {g : Y.G} (D : Descends f N I g) {M : X.Mod} (π : M →ₛₗ[f.ring] N)
    (hπ : ∀ d, Set.BijOn π (M.deg d) (N.deg (f.deg d + g))) {F} (hF : F ∈ N.formalDeg (I.map f.ring) g) :
    ∃ G ∈ M.formalDeg I 0, f.formal π subset_rfl G = F := by
  have cover (n) (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ M.deg s.deg, Y.Approx F n (f.ring s.val) (π m) := by
    obtain ⟨s, hs, e⟩ := D.surj n x _ (hF n)
    obtain ⟨_, hv, e⟩ := exists_lift (Mod.smul_mem _ (f.map_mem s.mem) (hF n)) e
    obtain ⟨m, hm, rfl⟩ := (hπ _).surjOn hv
    exact ⟨s, hs, m, hm, e.symm⟩
  obtain ⟨G, e⟩ := X.exists_formal (M := M) (I := I) (fun n a m => ∃ d, a ∈ X.deg d ∧ m ∈ M.deg d ∧ Y.Approx F n (f.ring a) (π m))
    (fun n x _ => (cover n x).imp fun s ⟨hs, m, e⟩ => ⟨hs, m, _, s.mem, e⟩) fun n n' a b m m' l ⟨d, ha, hm, r⟩ ⟨d', hb, hm', r'⟩ x _ => by
      have hv : b • m - a • m' ∈ M.deg (d + d') := sub_mem (M.smul_mem' hb hm) (M.smul_mem ha hm')
      obtain ⟨s, hs, e⟩ := D.inj n x _ _ ((hπ _).mapsTo hv) (by simpa using r.compat (r'.mono l))
      replace hv := M.smul_mem s.mem hv
      rw [← map_smulₛₗ, ← Ideal.map_pow] at e
      obtain ⟨v, ⟨a, b⟩, e⟩ := ideal_induction f (I ^ n) ((hπ _).mapsTo hv) e
        (.map π ((M.deg (s.deg + (d + d'))).toAddSubmonoid ⊓ (I ^ n • ⊤ : Submodule X.A M).toAddSubmonoid)) fun t ht v hv => by
          obtain ⟨w, hw, rfl⟩ := (hπ (s.deg + (d + d') - t.deg)).surjOn (a := v) (by rwa [map_sub, sub_add_eq_add_sub])
          exact ⟨t.val • w, ⟨M.smul_mem' t.mem hw, Submodule.smul_mem_smul ht trivial⟩, map_smulₛₗ ..⟩
      exact ⟨s, hs, (hπ _).injOn a hv e ▸ b⟩
  refine ⟨G, Mod.mem_formalDeg fun n x _ => (cover n x).imp fun s ⟨hs, m, r⟩ => ⟨hs, m, by simpa using r.1, e _ _ _ ⟨_, s.mem, r⟩⟩,
    formal_ext fun n y _ => ?_⟩
  obtain ⟨n', l, p⟩ := ((eventually_ge_atTop n).and (f.formal_approx π subset_rfl G n)).exists
  obtain ⟨s, hs, m, r⟩ := cover n' (f.pt y)
  exact ⟨f.form s, mt (f.mem_pt s.mem).2 hs, _, p _ _ (e _ _ _ ⟨_, s.mem, r⟩), r.2.mono l⟩

variable [Y.Projective] [Module.Finite Y.A N] (tf : Y.torsion N = ⊥) {h : Y.G} (hh : Y.Polarises h)
include tf hh

private theorem descends_aux {ι : Type} [Fintype ι] {y : ι → Y.A} (hy : ∀ i, y i ∈ Y.deg h) (irr : Y.irr ≤ (Ideal.span (.range y)).radical) {g : Y.G}
    (gen : ∀ b : ℕ, ∀ m ∈ N.deg (g + b • h), m ∈ level N (I.map f.ring) y b 0) : ∀ᶠ b : ℕ in atTop, Descends f N I (g + b • h) := by
  let J := I.map f.ring
  let L := level N J y
  obtain ⟨b₀, K⟩ := eventually_atTop.1 ((eventually_cocycle (N := N) J y).and (eventually_near_cocycle (N := N) J y))
  have cancel {P : Type} [AddCommGroup P] [Module Y.A P] (t : Y.torsion P = ⊥) {u v : P} (e : ∀ i, y i • u = y i • v) : u = v :=
    sub_eq_zero.1 <| t.le <| mem_torsion_iff_radical.2 <| irr.trans <| Ideal.radical_mono <| by
      simp [Ideal.span_le, Set.range_subset_iff, smul_sub, e]
  have step (b) (l : b₀ ≤ b) (n m) (e : ∀ i, y i • m ∈ L (b + 1) n) : m ∈ L b n :=
    ((K b l).1 n (y · • m) (fun _ _ => smul_comm ..) e).elim fun _ e => cancel tf e.2 ▸ e.1
  have next {P : Y.Mod} {d : Y.G} {b : ℕ} {m : P} (hm : m ∈ P.deg (d + b • h)) (i) : y i • m ∈ P.deg (d + (b + 1) • h) :=
    P.smul_mem' (hy i) hm (by module)
  have generated {E} (hE : Y.Generated E) : ∀ b ≥ b₀, ∀ m ∈ N.deg (E + g + b • h), m ∈ L b 0 := by
    obtain ⟨r, s, hs, c⟩ := hE.exists_forms
    refine descend ?_ fun b l e m hm => step b l _ _ fun i => e _ (next hm i)
    filter_upwards [hh.eventually_smul N ((irr_le_radical_span fun i => ⟨E, s i, hs i⟩).1 c) (E + g)] with b e m hm
    obtain ⟨v, hv, rfl⟩ := e m hm
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (gen _ _ (by simpa [add_assoc] using hv i))
  have ideal (x n d b) (l : b₀ ≤ b) (m) (hm : m ∈ N.deg (f.deg d + g + b • h)) (e : m ∈ (J ^ n • ⊤ : Submodule Y.A N)) : m ∈ above f x (L b n) := by
    refine ideal_induction f (I ^ n) hm (by rwa [Ideal.map_pow]) (above f x (L b n)).toAddSubmonoid fun s hs v hv => ?_
    obtain ⟨a, ha⟩ := X.exists_ample
    obtain ⟨r, ⟨t, ht, o⟩, e⟩ := ((ha x 0).and (ha.eventually_generated (d - s.deg))).exists
    have := Submodule.smul_mem_smul (Ideal.mem_map_of_mem f.ring hs) <| generated (e.comap f) b l _ <|
      N.smul_mem' (f.map_mem ht) hv (by simp only [map_add, map_sub, map_zero]; abel)
    exact ⟨⟨_, t, ht⟩, o, by simpa [L, J, level, smul_smul, mul_comm, Ideal.map_pow] using this⟩
  have inj (x n d) : ∀ b ≥ b₀, ∀ m ∈ N.deg (f.deg d + g + b • h), Y.toH (N.modIdeal (J ^ n)) (Submodule.Quotient.mk m) = 0 →
      m ∈ above f x (L b n) := by
    refine descend ?_ fun b l e m hm z => ?_
    · filter_upwards [hh.eventually_torsion (N.modIdeal (J ^ n)) (f.deg d + g), eventually_ge_atTop b₀] with b e l m hm z
      exact ideal x n d b l m hm ((Submodule.Quotient.mk_eq_zero _).1 (e _ ⟨m, hm, rfl⟩ (toH_eq_zero.1 z)))
    · exact (exists_common fun i => e _ (next hm i) (by simp [z])).imp fun s e => ⟨e.1, step b l _ _ fun i => 
        smul_comm (f.ring s.val) (y i) m ▸ e.2 i⟩
  filter_upwards [eventually_ge_atTop b₀] with b l
  refine ⟨fun n x d m hm z => above_mono Submodule.smul_le_right (inj x n d b l m (by rwa [add_assoc]) (toCohomology_mk_eq_zero_iff.2 z)), fun n x => ?_⟩
  revert b
  refine descend ((hh.eventually_good (N.modIdeal (J ^ n)) g).mono fun b e u hu => 
    ⟨1, x.ideal.one_notMem, by simpa using Set.image_subset_range _ _ (e.bijOn.surjOn hu)⟩) fun b l e u hu => ?_
  obtain ⟨s, hs, e⟩ := exists_common fun i => e _ (next hu i)
  choose m hm e using fun i => exists_lift (g := f.deg s.deg + g + (b + 1) • h) (Mod.smul_mem' _ (f.map_mem s.mem) (next hu i) (by abel)) (e i)
  obtain ⟨t, ht, p⟩ := exists_common fun i => ideal x 0 _ _ (by omega) _ (hm i) (by simp)
  obtain ⟨w, hw, q⟩ := exists_common fun i : ι × ι => inj x n _ _ (by omega) _ (sub_mem (next (hm i.2) i.1) (next (hm i.1) i.2)) (by
    simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_smul, J, e]; module)
  obtain ⟨v, c⟩ := (K b l).2 n (fun i => f.ring w.val • f.ring t.val • m i)
    (fun i j => by convert Submodule.smul_mem _ (f.ring t.val) (q (i, j)) using 1; module) fun i => Submodule.smul_mem _ _ (p i)
  refine ⟨w * t * s, x.isPrime.mul_notMem (x.isPrime.mul_notMem hw ht) hs, Submodule.Quotient.mk v, cancel (Y.torsion_H _) fun i => ?_⟩
  rw [← map_smul, ← Submodule.Quotient.mk_smul, ← (Submodule.Quotient.eq _).2 (c i)]
  simp only [Submodule.Quotient.mk_smul, map_smul, Form.val_mul, map_mul]
  rw [e]; module

theorem eventually_descends (hg : Y.Generated h) (g : Y.G) : ∀ᶠ b : ℕ in atTop, Descends f N I (g + b • h) := by
  obtain ⟨r, y, hy, c⟩ := hg.exists_forms
  obtain ⟨b₁, e⟩ := eventually_atTop.1 (hh.eventually_smul N ((irr_le_radical_span fun i => ⟨h, y i, hy i⟩).1 c) g)
  rw [← map_add_atTop_eq_nat b₁, eventually_map]
  refine (descends_aux f I tf hh hy c (g := g + b₁ • h) fun b => ?_).mono fun b e => by convert e using 1; module
  induction b with
  | zero => simp [level]
  | succ b ih =>
    intro m hm
    obtain ⟨v, hv, rfl⟩ := e (b₁ + (b + 1)) (by omega) m (by rwa [add_smul, ← add_assoc])
    rw [level, pow_succ', mul_smul]
    exact sum_mem fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) (ih _ (by convert hv i using 2; module))

end RamanujanBound.Variety.Lefschetz₂
