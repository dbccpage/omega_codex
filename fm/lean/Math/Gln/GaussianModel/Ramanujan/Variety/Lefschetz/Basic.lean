import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Sections
import Gln.GaussianModel.Ramanujan.Variety.Points.Coherent

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] {X : Variety k} {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] {I : Ideal X.A} {F G : X.formal M I} {n n' : ℕ} {a b : X.A} {m m' : M}

theorem Lefschetz₂.pow_smul_anti (h : n ≤ n') : (I ^ n' • ⊤ : Submodule X.A M) ≤ I ^ n • ⊤ := Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

namespace Point
variable {x : X.Point} {S T : Submodule X.A M} {s : X.Form}

variable (x S) in
def near : Submodule X.A M where
  carrier := {m | ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ S}
  zero_mem' := ⟨1, x.ideal.one_notMem, by simp⟩
  add_mem' := fun ⟨a, h, e⟩ ⟨b, h', e'⟩ => ⟨a * b, x.isPrime.mul_notMem h h', by
    rw [Form.val_mul, smul_add, mul_smul, mul_smul, smul_comm a.val]; exact add_mem (S.smul_mem _ e) (S.smul_mem _ e')⟩
  smul_mem' c _ := fun ⟨a, h, e⟩ => ⟨a, h, by rw [smul_comm]; exact S.smul_mem _ e⟩

theorem mem_near : m ∈ x.near S ↔ ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ S := .rfl
theorem le_near : S ≤ x.near S := fun _ h => ⟨1, x.ideal.one_notMem, by simpa⟩
@[gcongr] theorem near_mono (h : S ≤ T) : x.near S ≤ x.near T := fun _ ⟨s, a, b⟩ => ⟨s, a, h b⟩

theorem near_of_smul (hs : s.val ∉ x.ideal) (h : s.val • m ∈ x.near S) : m ∈ x.near S :=
  let ⟨t, a, b⟩ := h
  ⟨t * s, x.isPrime.mul_notMem a hs, by rwa [Form.val_mul, mul_smul]⟩

theorem map_near (h : m ∈ x.near S) (f : M →ₗ[X.A] N) {T : Submodule X.A N} (l : ∀ m ∈ S, f m ∈ x.near T) : f m ∈ x.near T :=
  let ⟨_, a, b⟩ := h
  near_of_smul a (by simpa using l _ b)

theorem near_le (l : S ≤ x.near T) : x.near S ≤ x.near T := fun _ h => map_near h .id l

end Point

variable (X) in
def Approx (F : X.formal M I) (n : ℕ) (a : X.A) (m : M) : Prop := a • F.1 n = X.toH _ (Submodule.Quotient.mk m)

variable (X I) in
def mapFormal (f : M →ₗ[X.A] N) : X.formal M I →ₗ[X.A] X.formal N I where
  toFun F := ⟨fun n => X.mapH 0 (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top (I ^ n) f)) (F.1 n), fun m n h => by
    beta_reduce
    rw [← F.2 m n h, mapH_mapH, mapH_mapH]
    congr 2
    ext; rfl⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem toFormal_val (m : M) (n : ℕ) : (X.toFormal M I m).1 n = X.toH _ (Submodule.Quotient.mk m) := rfl

theorem mapFormal_val (f : M →ₗ[X.A] N) (F : X.formal M I) (n : ℕ) :
    (X.mapFormal I f F).1 n = X.mapH 0 (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top (I ^ n) f)) (F.1 n) := rfl

theorem Lefschetz₂.toCohomology_mk_eq_zero_iff {S : Submodule X.A M} : X.toH (M ⧸ S) (Submodule.Quotient.mk m) = 0 ↔ ∀ x : X.Point, m ∈ x.near S := by
  simp only [toH_eq_zero, mem_torsion_iff_forms, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Point.mem_near]

theorem exists_approx_pow (F : X.formal M I) (n : ℕ) (ha : a ∈ X.irr.radical) : ∃ (e : ℕ) (m : M), X.Approx F n (a ^ e) m :=
  (exists_toH_eq_pow_smul ha (F.1 n)).imp fun _ h => ((Submodule.Quotient.mk_surjective _).exists.1 h).imp fun _ => Eq.symm

theorem exists_approx (F : X.formal M I) (n : ℕ) (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, X.Approx F n s.val m := by
  obtain ⟨s, a, b⟩ := x.exists_form
  obtain ⟨e, h⟩ := exists_approx_pow F n (Ideal.le_radical a)
  exact ⟨s ^ e, fun c => b (x.isPrime.mem_of_pow_mem _ c), h⟩

theorem smul_eq_toFormal : a • F = X.toFormal M I m ↔ ∀ n, X.Approx F n a m := Subtype.ext_iff.trans funext_iff

theorem approx_toFormal (m : M) (n : ℕ) (a : X.A) : X.Approx (X.toFormal M I m) n a (a • m) := by simp [Approx]

theorem approx_zero (n : ℕ) (a : X.A) : X.Approx (0 : X.formal M I) n a 0 := by simp [Approx]

theorem approx_smul : X.Approx (b • F) n a m ↔ X.Approx F n (a * b) m := by simp [Approx, mul_smul]

namespace Approx
variable (h : X.Approx F n a m)
include h

theorem mono (l : n' ≤ n) : X.Approx F n' a m := by
  rw [Approx, ← F.2 _ _ l, ← map_smul, h, mapH_toH]; rfl

theorem mul_left (b : X.A) : X.Approx F n (b * a) (b • m) := by rw [Approx, mul_smul, h]; simp
theorem mul_right (b : X.A) : X.Approx F n (a * b) (b • m) := mul_comm a b ▸ h.mul_left b
theorem smul (b : X.A) : X.Approx (b • F) n a (b • m) := approx_smul.2 (h.mul_right b)
theorem add (h' : X.Approx G n a m') : X.Approx (F + G) n a (m + m') := by simp_all [Approx]
theorem sub (h' : X.Approx G n a m') : X.Approx (F - G) n a (m - m') := by simp_all [Approx, smul_sub]

theorem congr (e : m - m' ∈ (I ^ n • ⊤ : Submodule X.A M)) : X.Approx F n a m' := by rw [Approx, h, (Submodule.Quotient.eq _).2 e]

theorem compat (h' : X.Approx F n b m') (x : X.Point) : b • m - a • m' ∈ x.near (I ^ n • ⊤) :=
  Lefschetz₂.toCohomology_mk_eq_zero_iff.1 (by rw [Submodule.Quotient.mk_sub, map_sub, ← h.mul_right b, ← h'.mul_left a, sub_self]) x

theorem near (e : F.1 n = 0) (x : X.Point) : m ∈ x.near (I ^ n • ⊤) := Lefschetz₂.toCohomology_mk_eq_zero_iff.1 (by rw [← h, e, smul_zero]) x

theorem map (f : M →ₗ[X.A] N) : X.Approx (X.mapFormal I f F) n a (f m) := by
  rw [Approx, mapFormal_val, ← map_smul, h, mapH_toH]; rfl

end Approx

@[simp] theorem mapFormal_toFormal (f : M →ₗ[X.A] N) (m : M) : X.mapFormal I f (X.toFormal M I m) = X.toFormal N I (f m) := by
  ext; simp [mapFormal_val]

@[simp] theorem mapFormal_id : X.mapFormal I (.id : M →ₗ[X.A] M) = .id := by ext; simp [mapFormal_val]

theorem mapFormal_mapFormal (f : M →ₗ[X.A] N) (g : N →ₗ[X.A] P) (F) : X.mapFormal I g (X.mapFormal I f F) = X.mapFormal I (g ∘ₗ f) F := by
  ext; simp only [mapFormal_val, mapH_mapH]; congr 2; ext; rfl

theorem mapFormal_comp (f : M →ₗ[X.A] N) (g : N →ₗ[X.A] P) : X.mapFormal I (g ∘ₗ f) = X.mapFormal I g ∘ₗ X.mapFormal I f :=
  LinearMap.ext fun _ => (mapFormal_mapFormal ..).symm

theorem mapFormal_add (f g : M →ₗ[X.A] N) : X.mapFormal I (f + g) = X.mapFormal I f + X.mapFormal I g := by
  ext F n
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, mapFormal_val]
  rw [← LinearMap.add_apply, ← mapH_add]; congr 2; ext; rfl

theorem mapFormal_smul (a : X.A) (f : M →ₗ[X.A] N) : X.mapFormal I (a • f) = a • X.mapFormal I f := by
  ext F n
  simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, mapFormal_val]
  rw [← LinearMap.smul_apply, ← mapH_smul]; congr 2; ext; rfl

variable (X I M N) in
@[simps] def mapFormalₗ : (M →ₗ[X.A] N) →ₗ[X.A] X.formal M I →ₗ[X.A] X.formal N I := ⟨⟨X.mapFormal I, mapFormal_add⟩, mapFormal_smul⟩

@[simp] theorem mapFormal_zero : X.mapFormal I (0 : M →ₗ[X.A] N) = 0 := (X.mapFormalₗ M N I).map_zero

theorem mapFormal_sum {ι : Type*} (t : Finset ι) (f : ι → M →ₗ[X.A] N) : X.mapFormal I (∑ i ∈ t, f i) = ∑ i ∈ t, X.mapFormal I (f i) :=
  map_sum (X.mapFormalₗ M N I) f t

variable [X.Homog I]

theorem Lefschetz₂.everywhere (n : ℕ) {p : X.A → Prop} (h : ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ p s.val) (h' : ∀ a ∈ I ^ n, p a)
    (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ p s.val := by
  by_cases z : x ∈ X.zeros I
  · exact h x z
  obtain ⟨s, a, b⟩ := exists_form z
  exact ⟨s ^ n, fun c => b (x.isPrime.mem_of_pow_mem _ c), h' _ (Ideal.pow_mem_pow a n)⟩

theorem Lefschetz₂.section_eq_zero {u : X.H 0 (M ⧸ (I ^ n • ⊤ : Submodule X.A M))}
    (h : ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • u = 0) : u = 0 :=
  (X.torsion_H _).le <| mem_torsion_iff_forms.2 <| Lefschetz₂.everywhere n (p := (· • u = 0)) h fun _ ha =>
    smul_H_eq_zero ((Submodule.Quotient.mk_surjective _).forall.2 fun _ =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha Submodule.mem_top)) u

theorem Lefschetz₂.toCohomology_mk_eq_mk (h : ∀ x ∈ X.zeros I, m - m' ∈ x.near (I ^ n • ⊤)) :
    X.toH (M ⧸ (I ^ n • ⊤ : Submodule X.A M)) (Submodule.Quotient.mk m) = X.toH _ (Submodule.Quotient.mk m') := by
  rw [← sub_eq_zero, ← map_sub, ← Submodule.Quotient.mk_sub]
  exact toCohomology_mk_eq_zero_iff.2 <| everywhere n (p := (· • (m - m') ∈ (I ^ n • ⊤ : Submodule X.A M))) h fun _ ha => Submodule.smul_mem_smul ha trivial

theorem formal_eq_zero (h : ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • F = 0) : F = 0 := by
  ext n
  exact Lefschetz₂.section_eq_zero fun x z => (h x z).imp fun s e => ⟨e.1, congrArg (·.1 n) e.2⟩

theorem formal_ext (h : ∀ n, ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, X.Approx F n s.val m ∧ X.Approx G n s.val m) : F = G := by
  ext n
  exact sub_eq_zero.1 <| Lefschetz₂.section_eq_zero fun x z => (h n x z).imp fun s ⟨a, _, b, c⟩ => ⟨a, by rw [smul_sub, b, c, sub_self]⟩

theorem formal_eq_zero_of_near (h : ∀ n, ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ x.near (I ^ n • ⊤), X.Approx F n s.val m) :
    F = 0 := formal_ext fun n x z => by
  obtain ⟨s, hs, m, ⟨t, ht, e⟩, a⟩ := h n x z
  exact ⟨t * s, x.isPrime.mul_notMem ht hs, 0, (a.mul_left t.val).congr (by simpa), approx_zero ..⟩

theorem exists_formal (R : ℕ → X.A → M → Prop) (cover : ∀ n, ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, R n s.val m)
    (compat : ∀ n n' a b m m', n ≤ n' → R n a m → R n' b m' → ∀ x ∈ X.zeros I, b • m - a • m' ∈ x.near (I ^ n • ⊤)) :
    ∃ F : X.formal M I, ∀ n a m, R n a m → X.Approx F n a m := by
  have (n : ℕ) : ∃ u : X.H 0 (M ⧸ (I ^ n • ⊤ : Submodule X.A M)), ∀ a m, R n a m → a • u = X.toH _ (Submodule.Quotient.mk m) := by
    let ι := {p : X.A × M // R n p.1 p.2 ∨ p.1 ∈ I ^ n ∧ p.2 = 0}
    refine (exists_glue (fun p : ι => p.1.1) ?_ (fun p => X.toH _ (Submodule.Quotient.mk p.1.2)) ?_).imp fun u e a m r => e ⟨(a, m), .inl r⟩
    · choose s a m b using Lefschetz₂.everywhere n (p := fun a => ∃ m, R n a m ∨ a ∈ I ^ n ∧ m = 0)
        (fun x z => (cover n x z).imp fun _ e => ⟨e.1, e.2.imp fun _ => .inl⟩) fun _ h => ⟨0, .inr ⟨h, rfl⟩⟩
      exact ((irr_le_radical_span s).2 fun x => ⟨x, a x⟩).trans <| Ideal.radical_mono <| Ideal.span_mono <|
        Set.range_subset_iff.2 fun x => ⟨⟨(_, m x), b x⟩, rfl⟩
    · rintro ⟨⟨a, m⟩, h⟩ ⟨⟨b, m'⟩, h'⟩
      simp only [← map_smul, ← Submodule.Quotient.mk_smul] at h h' ⊢
      refine Lefschetz₂.toCohomology_mk_eq_mk fun x z => ?_
      obtain h | ⟨h, rfl⟩ := h
      · obtain h' | ⟨h', rfl⟩ := h'
        · exact compat n n _ _ _ _ le_rfl h' h x z
        · exact Point.le_near (by simpa using Submodule.smul_mem_smul h' Submodule.mem_top)
      · exact Point.le_near (by simpa using Submodule.smul_mem_smul h Submodule.mem_top)
  choose u e using this
  refine ⟨⟨u, fun n n' l => sub_eq_zero.1 <| Lefschetz₂.section_eq_zero fun x z => ?_⟩, e⟩
  obtain ⟨⟨s, hs, m, r⟩, t, ht, m', r'⟩ := And.intro (cover n x z) (cover n' x z)
  refine ⟨s * t, x.isPrime.mul_notMem hs ht, ?_⟩
  rw [smul_sub, sub_eq_zero, Form.val_mul, mul_smul, ← map_smul, e _ _ _ r', mul_comm, mul_smul, e _ _ _ r, mapH_toH]
  simpa using (Lefschetz₂.toCohomology_mk_eq_mk (compat _ _ _ _ _ _ l r r')).symm

namespace Mod
variable {M N : X.Mod} {g h : X.G} {F : X.formal M I}

theorem toFormal_mem {m : M} (hm : m ∈ M.deg g) : X.toFormal M I m ∈ M.formalDeg I g := fun n =>
  (M.modIdeal (I ^ n)).toH.map_mem ⟨m, hm, rfl⟩

theorem smul_mem_formalDeg (ha : a ∈ X.deg g) (hF : F ∈ M.formalDeg I h) : a • F ∈ M.formalDeg I (g + h) := fun n =>
  ((M.modIdeal (I ^ n)).H 0).smul_mem ha (hF n)

theorem approx_proj (hF : F ∈ M.formalDeg I g) {m : M} (e : X.Approx F n a m) (h : X.G) : X.Approx F n (X.O.proj h a) (M.proj (h + g) m) := by
  have := proj_hom (M.modIdeal (I ^ n)).toH (h + g) (M.toQuot _ m)
  rwa [proj_hom (M.toQuot _), show (M.modIdeal (I ^ n)).toH (M.toQuot _ m) = a • F.1 n from e.symm,
    proj_smul_right _ (hF n), add_sub_cancel_right] at this

theorem exists_approx (hF : F ∈ M.formalDeg I g) (n : ℕ) (x : X.Point) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ M.deg (s.deg + g), X.Approx F n s.val m :=
  (X.exists_approx F n x).imp fun s ⟨a, m, e⟩ => ⟨a, _, M.proj_mem _ m, X.O.proj_of_mem s.mem ▸ approx_proj hF e s.deg⟩

theorem exists_numerator (hF : F ∈ M.formalDeg I g) (ha : a ∈ X.deg h) (e : ∃ m, a • F = X.toFormal M I m) :
    ∃ m ∈ M.deg (h + g), a • F = X.toFormal M I m :=
  e.elim fun m e => ⟨_, M.proj_mem _ m, smul_eq_toFormal.2 fun n => X.O.proj_of_mem ha ▸ approx_proj hF (smul_eq_toFormal.1 e n) h⟩

theorem mem_formalDeg (H : ∀ n, ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ M.deg (s.deg + g), X.Approx F n s.val m) :
    F ∈ M.formalDeg I g := fun n => by
  refine (mem_iff_proj _).2 <| sub_eq_zero.1 <| Lefschetz₂.section_eq_zero fun x z => (H n x z).imp fun s ⟨a, m, hm, e⟩ => ⟨a, ?_⟩
  rw [smul_sub, ← proj_add_smul ((M.modIdeal (I ^ n)).H 0) s.mem, e, sub_eq_zero]
  exact proj_of_mem _ (toFormal_mem hm n)

theorem mapFormal_mem_add {f : M →ₗ[X.A] N} (hf : f ∈ M.homDeg N h) (hF : F ∈ M.formalDeg I g) : X.mapFormal I f F ∈ N.formalDeg I (g + h) :=
  mem_formalDeg fun n x _ => (exists_approx hF n x).imp fun _ ⟨a, m, hm, e⟩ => ⟨a, _, add_assoc _ g h ▸ hf _ m hm, e.map f⟩

theorem mapFormal_mem (f : M ⟶ N) (hF : F ∈ M.formalDeg I g) : X.mapFormal I f.hom F ∈ N.formalDeg I g :=
  mem_formalDeg fun n x _ => (exists_approx hF n x).imp fun _ ⟨a, _, hm, e⟩ => ⟨a, _, f.map_mem hm, e.map _⟩

theorem formalDeg_twist : (M.twist h).formalDeg I g = M.formalDeg I (g + h) := by
  ext F
  constructor <;> intro hF
  · exact mem_formalDeg fun n x _ => by simpa [add_assoc] using exists_approx hF n x
  · exact mem_formalDeg (M := M.twist h) fun n x _ => by simpa [add_assoc] using exists_approx (M := M) hF n x

end Mod
end RamanujanBound.Variety
