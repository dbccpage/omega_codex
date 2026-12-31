import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms

noncomputable section
namespace RamanujanBound.Variety
open Function Point
variable {k : Type} [CommRing k] (X : Variety k) {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] {I : Ideal X.A}

theorem Lefschetz₂.artinRees {R M N : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] (I : Ideal R) (f : M →ₗ[R] N) :
    ∃ c : ℕ, ∀ (n : ℕ) (m : M), f m ∈ (I ^ (n + c) • ⊤ : Submodule R N) → ∃ m' ∈ (I ^ n • ⊤ : Submodule R M), f m' = f m := by
  refine (I.exists_pow_inf_eq_pow_smul f.range).imp fun c e n m h => Submodule.mem_map.1 ?_
  rw [Submodule.map_smul'', Submodule.map_top]
  exact Submodule.smul_mono (by simp) inf_le_right ((e (n + c) (by simp)).le ⟨h, m, rfl⟩)

def FormalEmbedding (I : Ideal X.A) (f : M →ₗ[X.A] N) : Prop :=
  ∀ n : ℕ, ∃ n' : ℕ, ∀ m, f m ∈ (I ^ n' • ⊤ : Submodule X.A N) → ∀ x ∈ X.zeros I, m ∈ x.near (I ^ n • ⊤)

def FormalExact (I : Ideal X.A) (f : M →ₗ[X.A] N) (g : N →ₗ[X.A] P) : Prop :=
  ∀ n : ℕ, ∃ n' : ℕ, ∀ m, g m ∈ (I ^ n' • ⊤ : Submodule X.A P) → ∀ x ∈ X.zeros I, m ∈ x.near (f.range ⊔ I ^ n • ⊤)

variable {X} {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} {x : X.Point}

theorem Point.near_of_map {S : Submodule X.A M} {T : Submodule X.A N} (l : ∀ m, f m ∈ T → m ∈ x.near S) {m : M} (h : f m ∈ x.near T) :
    m ∈ x.near S := h.elim fun _ e => near_of_smul e.1 (l _ (by simpa using e.2))

namespace FormalExact
variable (e : ∀ x ∈ X.zeros I, ∀ m, g m = 0 → m ∈ x.near f.range)
include e

theorem of_lift (l : ∀ n : ℕ, ∃ n' : ℕ, ∀ m, g m ∈ (I ^ n' • ⊤ : Submodule X.A P) → ∀ x ∈ X.zeros I, g m ∈ x.near (.map g (I ^ n • ⊤))) :
    X.FormalExact I f g := fun n => (l n).imp fun _ l m h x z => near_of_map (f := g) (T := .map g (I ^ n • ⊤)) (fun m ⟨m', a, b⟩ => by
  simpa using add_mem (near_mono le_sup_left (e x z (m - m') (by simp [b]))) (le_near (Submodule.mem_sup_right a))) (l m h x z)

theorem of_finite [IsNoetherianRing X.A] [Module.Finite X.A P] : X.FormalExact I f g :=
  (Lefschetz₂.artinRees I g).elim fun _ l => of_lift e fun n => ⟨_, fun m h _ _ => le_near (l n m h)⟩

theorem of_surj (s : ∀ x ∈ X.zeros I, ∀ p, p ∈ x.near g.range) : X.FormalExact I f g :=
  of_lift e fun n => ⟨n, fun _ h x z => Submodule.smul_le.2 (fun a ha p _ => map_near (s x z p) (LinearMap.lsmul X.A P a)
    (T := .map g (I ^ n • ⊤)) fun _ ⟨m, e⟩ => le_near ⟨a • m, Submodule.smul_mem_smul ha trivial, by simp [e]⟩) h⟩

end FormalExact

theorem formalEmbedding_iff : X.FormalEmbedding I f ↔ X.FormalExact I (0 : M →ₗ[X.A] M) f := by simp [FormalEmbedding, FormalExact]

theorem FormalEmbedding.of_finite [IsNoetherianRing X.A] [Module.Finite X.A N] (h : ∀ x ∈ X.zeros I, ∀ m, f m = 0 → m ∈ x.near ⊥) :
    X.FormalEmbedding I f := formalEmbedding_iff.2 (.of_finite (by simpa using h))

theorem Lefschetz₂.krull [IsNoetherianRing X.A] [Module.Finite X.A N] {S : Submodule X.A N} {m : N} (z : x ∈ X.zeros I)
    (h : ∀ n : ℕ, ∃ a ∉ x.ideal, a • m ∈ S ⊔ I ^ n • ⊤) : ∃ a ∉ x.ideal, a • m ∈ S := by
  obtain ⟨c, l⟩ := artinRees I (S.mkQ ∘ₗ .toSpanSingleton X.A N m)
  obtain ⟨a, ha, e⟩ := h (1 + c)
  obtain ⟨b, hb, e⟩ := l 1 a (sup_le (S.le_comap_mkQ _) (Submodule.smul_top_le_comap_smul_top _ _) e)
  exact ⟨b - a, fun h => ha (by simpa using sub_mem (z (by simpa using hb : b ∈ I)) h), sub_smul b a m ▸ (Submodule.Quotient.eq S).1 e⟩

variable [X.Homog I]

namespace FormalEmbedding
variable (h : X.FormalEmbedding I f)
include h

omit [X.Homog I] in
theorem near (n : ℕ) : ∃ n' ≥ n, ∀ x ∈ X.zeros I, ∀ m, f m ∈ x.near (I ^ n' • ⊤) → m ∈ x.near (I ^ n • ⊤) :=
  (h n).elim fun n' e => ⟨max n n', le_max_left .., fun x z _ => near_of_map fun m l => e m (Lefschetz₂.pow_smul_anti (le_max_right ..) l) x z⟩

theorem injective : Injective (X.mapFormal I f) := (injective_iff_map_eq_zero _).2 fun F e => formal_eq_zero_of_near fun n x z => by
  obtain ⟨n', l, h⟩ := h.near n
  obtain ⟨s, hs, m, a⟩ := exists_approx F n' x
  exact ⟨s, hs, m, h x z m ((a.map f).near (by simp [e]) x), a.mono l⟩

theorem exists_preimage {G : X.formal N I} (H : ∀ n, ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, X.Approx G n s.val (f m)) :
    ∃ F, X.mapFormal I f F = G := by
  choose ν l h using h.near
  obtain ⟨F, e⟩ := exists_formal (I := I) (fun n a m => X.Approx G (ν n) a (f m)) (fun n => H _) fun n n' a b m m' le r r' x z => by
    obtain o | o := le_total (ν n) (ν n')
    · exact h n x z _ (by simpa using r.compat (r'.mono o) x)
    · exact near_mono (Lefschetz₂.pow_smul_anti le) (h n' x z _ (by simpa using (r.mono o).compat r' x))
  exact ⟨F, formal_ext fun n x z => (H (ν n) x z).imp fun s ⟨a, m, r⟩ => ⟨a, _, (e _ _ _ r).map f, r.mono (l n)⟩⟩

theorem exact (e : X.FormalExact I f g) (c : ∀ x ∈ X.zeros I, ∀ m, g (f m) ∈ x.near ⊥) : Exact (X.mapFormal I f) (X.mapFormal I g) := fun G => by
  refine ⟨fun G0 => h.exists_preimage fun n x z => ?_, ?_⟩
  · obtain ⟨n', e⟩ := e n
    obtain ⟨s, hs, m, a⟩ := exists_approx G (max n n') x
    obtain ⟨t, ht, b⟩ := near_of_map (fun m l => e m l x z) (((a.mono (le_max_right ..)).map g).near (by simp [G0]) x)
    obtain ⟨_, ⟨m', rfl⟩, i, hi, b⟩ := Submodule.mem_sup.1 b
    exact ⟨t * s, x.isPrime.mul_notMem ht hs, m', ((a.mono (le_max_left ..)).mul_left t.val).congr (by simpa [← b])⟩
  · rintro ⟨F, rfl⟩
    exact formal_eq_zero_of_near fun n x z => (exists_approx F n x).imp fun s ⟨hs, m, a⟩ => ⟨hs, _, near_mono bot_le (c x z m), (a.map f).map g⟩

end FormalEmbedding

variable {M N P : X.Mod} {f : M ⟶ N} {g : N ⟶ P} {d : X.G}

theorem FormalEmbedding.mem_iff (h : X.FormalEmbedding I f.hom) {F : X.formal M I} :
    X.mapFormal I f.hom F ∈ N.formalDeg I d ↔ F ∈ M.formalDeg I d := by
  refine ⟨fun hF => Mod.mem_formalDeg fun n x z => ?_, Mod.mapFormal_mem f⟩
  obtain ⟨n', l, h⟩ := h.near n
  obtain ⟨s, hs, m, a⟩ := exists_approx F n' x
  obtain ⟨t, ht, e⟩ := h x z (m - M.proj (s.deg + d) m) <| near_of_smul hs <| by
    simpa [X.O.proj_of_mem s.mem, smul_sub] using (a.map f.hom).compat (Mod.approx_proj hF (a.map f.hom) s.deg) x
  exact ⟨t * s, x.isPrime.mul_notMem ht hs, _, M.smul_mem' t.mem (M.proj_mem (s.deg + d) m) (add_assoc ..).symm,
    ((a.mono l).mul_left t.val).congr (by rwa [← smul_sub])⟩

omit [X.Homog I] in
theorem InjOn.formalEmbedding [IsNoetherianRing X.A] [Module.Finite X.A N] (h : X.InjOn (X.zeros I) f.hom) : X.FormalEmbedding I f.hom :=
  .of_finite ((Mod.injOn_iff f).1 h)

omit [X.Homog I] in
theorem IsoOn.formalEmbedding (h : X.IsoOn (X.zeros I) f.hom) : X.FormalEmbedding I f.hom :=
  formalEmbedding_iff.2 (.of_surj (fun x z m e => near_mono bot_le ((Mod.injOn_iff f).1 h.inj x z m e)) ((Mod.surjOn_iff f).1 h.surj))

theorem IsoOn.mapFormal_bijective (h : X.IsoOn (X.zeros I) f.hom) : Bijective (X.mapFormal I f.hom) := by
  refine ⟨h.formalEmbedding.injective, fun G => h.formalEmbedding.exists_preimage fun n x z => ?_⟩
  obtain ⟨s, hs, m, a⟩ := exists_approx G n x
  obtain ⟨t, ht, m', e⟩ := (Mod.surjOn_iff f).1 h.surj x z m
  exact ⟨t * s, x.isPrime.mul_notMem ht hs, m', e ▸ a.mul_left t.val⟩

variable [IsNoetherianRing X.A] [Module.Finite X.A N]

theorem ExactOn.mapFormal [Module.Finite X.A P] (e : X.ExactOn (X.zeros I) f.hom g.hom) (h : X.InjOn (X.zeros I) f.hom) (c : ∀ m, g (f m) = 0) :
    Exact (X.mapFormal I f.hom) (X.mapFormal I g.hom) :=
  h.formalEmbedding.exact (.of_finite ((Mod.exactOn_iff f g c).1 e)) (by simp [c])

theorem Mod.near_of_forall {S : Submodule X.A N} [N.Homog S] {m : N} (z : x ∈ X.zeros I) (h : ∀ n : ℕ, m ∈ x.near (S ⊔ I ^ n • ⊤)) :
    m ∈ x.near S := N.mem_of_proj_mem fun d => by
  obtain ⟨a, ha, e⟩ := Lefschetz₂.krull (S := S) (m := N.proj d m) z fun n => (h n).elim fun s e =>
    ⟨_, e.1, N.proj_add_smul s.mem d m ▸ N.proj_mem_of_mem e.2 _⟩
  exact N.exists_form_smul_mem (N.proj_mem d m) ha e

theorem near_of_formal {m : N} {F : X.formal M I} (h : X.mapFormal I f.hom F = X.toFormal N I m) (z : x ∈ X.zeros I) :
    m ∈ x.near f.hom.range := N.near_of_forall z fun n => by
  obtain ⟨s, hs, m', a⟩ := exists_approx F n x
  have := (approx_toFormal m n 1).compat (h ▸ a.map f.hom) x
  exact near_of_smul hs (by simpa using add_mem (near_mono le_sup_right this) (le_near (Submodule.mem_sup_left (f.hom.mem_range_self m'))))

theorem toFormal_eq_zero {m : N} : X.toFormal N I m = 0 ↔ ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m = 0 :=
  ⟨fun h x z => N.near_of_forall (S := ⊥) z fun n => by simpa using (approx_toFormal (I := I) m n 1).near (by simp [h]) x,
    fun h => formal_eq_zero fun x z => (h x z).imp fun s e => ⟨e.1, by rw [← map_smul, e.2, map_zero]⟩⟩

end RamanujanBound.Variety
