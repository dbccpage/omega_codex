import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.FlatBaseChange
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Kunneth
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.WeakLefschetz
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Function
variable {k : Type} [Field k] {X Y : Variety k} {I : Ideal X.A} [X.Homog I] {J : Ideal Y.A} [Y.Homog J]

variable (I J) in
theorem exists_isBox_modIdeal :
    ∃ μ : IsBox (X.O.modIdeal I) (Y.O.modIdeal J) ((X.prod Y).O.modIdeal (I.map (X.fst Y).ring ⊔ J.map (X.snd Y).ring)),
      ∀ a b, μ.equiv (Submodule.Quotient.mk a ⊗ₜ Submodule.Quotient.mk b) = Submodule.Quotient.mk (a ⊗ₜ b) := by
  let S : Submodule (X.prod Y).A (X.prod Y).A := (I.map (X.fst Y).ring ⊔ J.map (X.snd Y).ring) • ⊤
  let e : (X.O.modIdeal I) ⊗[k] (Y.O.modIdeal J) ≃ₗ[k] (X.prod Y).A ⧸ S :=
    quotientTensorQuotientEquiv ((I • ⊤ : Ideal X.A).restrictScalars k) ((J • ⊤ : Ideal Y.A).restrictScalars k) ≪≫ₗ
      Submodule.quotEquivOfEq _ (S.restrictScalars k) (by
        rw [show I • ⊤ = I from I.mul_top, show J • ⊤ = J from J.mul_top, show S = _ from Ideal.mul_top _, Submodule.restrictScalars_sup]
        exact congrArg₂ _ I.map_includeLeft_eq.symm J.map_includeRight_eq.symm)
  have eq (a b) : e (Submodule.Quotient.mk a ⊗ₜ Submodule.Quotient.mk b) = Submodule.Quotient.mk (a ⊗ₜ b) := rfl
  refine ⟨⟨e, ?_, ?_, ?_⟩, eq⟩
  · rintro c ⟨a⟩ ⟨b⟩
    exact congrArg S.mkQ ((IsBox.O X Y).smul_left c a b)
  · rintro c ⟨a⟩ ⟨b⟩
    exact congrArg S.mkQ ((IsBox.O X Y).smul_right c a b)
  · rintro g h _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, (IsBox.O X Y).mem ha hb, rfl⟩

variable [X.Projective] [Y.Projective]

namespace Mod
variable {M : X.Mod} [Module.Finite X.A M]

theorem LocalWeakLefschetz.exists_level (w : M.LocalWeakLefschetz I) (g : X.G) {x : X.Point} (z : x ∈ X.zeros I) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ n, ∃ (n' : ℕ) (h : n ≤ n'), ∀ u ∈ ((M.modIdeal (I ^ n')).H 0).deg g,
      ∃ m, s.val • X.mapH 0 (Submodule.factorPow I M h) u = X.toH _ (Submodule.Quotient.mk m) :=
  (w g x z).imp fun _ ⟨hs, e⟩ => ⟨hs, fun n => (M.exists_formal_lift I g n).imp fun _ ⟨h, l⟩ => ⟨h, fun u hu =>
    (l u hu).elim fun F ⟨hF, r⟩ => (e F hF).imp fun _ e => r ▸ smul_eq_toFormal.1 e n⟩⟩

theorem localWeakLefschetz_of_factor (H : ∀ g, ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ n : ℕ,
    ∃ (n' : ℕ) (Q : X.Mod) (p : M ⟶ Q) (q : Q →ₗ[X.A] M.modIdeal (I ^ n)), n ≤ n' ∧ I ^ n' • ⊤ ≤ p.hom.ker ∧
      (∀ m, q (p m) = Submodule.Quotient.mk m) ∧ ∀ u : (Q.H 0).deg g, s.val • X.mapH 0 q u ∈ (X.toH _).range) : M.LocalWeakLefschetz I := fun g x z =>
  (H g x z).imp fun s ⟨hs, H⟩ => ⟨hs, fun F hF => exists_eq_toFormal hF fun n => by
    obtain ⟨n', Q, p, q, l, ker, e, H⟩ := H n
    let p' := ofHom (M.modIdeal (I ^ n')) Q (Submodule.liftQ _ _ ker) (by rintro g _ ⟨m, h, rfl⟩; exact p.map_mem h)
    obtain ⟨⟨m⟩, r⟩ := H ⟨X.mapH 0 p'.hom (F.1 n'), (mapH p' 0).map_mem (hF n')⟩
    rw [mapH_mapH, show q ∘ₗ p'.hom = Submodule.factorPow I M l by ext; apply e, F.2] at r
    exact ⟨m, r.symm⟩⟩

end Mod

theorem WeakLefschetz₃.extend (w : X.WeakLefschetz₃ I) (K : Type) [Field K] [Algebra k K] : (X.extend K).WeakLefschetz₃ (I.map (X.extendMap K).ring) := by
  let f := X.extendMap K
  refine ⟨f.zeros_map (I := I) ▸ w.nonempty.preimage (X.pt_extend_surjective K), Mod.localWeakLefschetz_of_factor fun g y z => ?_⟩
  obtain ⟨s, hs, H⟩ := w.out.exists_level g (f.le_pt.2 z)
  refine ⟨f.form s, mt (f.mem_pt s.mem).2 hs, fun n => ?_⟩
  obtain ⟨n', l, H⟩ := H n
  let M := X.O.modIdeal (I ^ n')
  let u : X.O.modIdeal (I ^ n) →ₛₗ[f.ring] (X.extend K).O.modIdeal (I.map f.ring ^ n) :=
    Submodule.mapQ _ _ f.ring.toSemilinearMap (by simp only [smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]; exact Ideal.le_comap_map (f := f.ring))
  obtain ⟨q, e⟩ : ∃ q : f.Pull M →ₗ[(X.extend K).A] _, ∀ m, u (Submodule.factorPow I _ l m) = q (f.toPull M m) :=
    ⟨f.descLin (u.comp (Submodule.factorPow I _ l)), fun _ => by rw [Map.descLin_toPull]; rfl⟩
  refine ⟨n', f.pull M, ⟨.toSpanSingleton _ _ (f.toPull M (Submodule.Quotient.mk 1)), fun {g b} hb =>
    Submodule.subset_span ⟨g, 0, b, hb, _, ⟨1, X.one_mem, rfl⟩, by simp, rfl⟩⟩, q, l, ?_, fun (b : (X.extend K).A) => ?_, fun c => ?_⟩
  · rw [smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
    refine Ideal.map_le_iff_le_comap.2 fun a ha => show f.ring a • f.toPull M _ = 0 from ?_
    rw [← map_smulₛₗ, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha Submodule.mem_top), map_zero]
  · change q (b • f.toPull M _) = _
    rw [q.map_smul, ← e]
    exact congrArg Submodule.Quotient.mk (mul_one b)
  obtain ⟨c, rfl⟩ := (M.extendH K 0 g).surjective c
  induction c with
  | add _ _ a b => simpa only [map_add, Submodule.coe_add, smul_add] using add_mem a b
  | tmul a c =>
    obtain ⟨m, r⟩ := H c c.2
    rw [Mod.extendH_tmul, ← algebraMap_smul (X.extend K).A a, map_smul, smul_comm, ← f.mapH_natural _ u _ q e, Map.form_val, ← map_smulₛₗ, r,
      Map.mapH_toH]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩

theorem WeakLefschetz₃.prod (w : X.WeakLefschetz₃ I) (w' : Y.WeakLefschetz₃ J) : (X.prod Y).WeakLefschetz₃ (I.map (X.fst Y).ring ⊔ J.map (X.snd Y).ring) := by
  have Z : (X.prod Y).zeros (I.map (X.fst Y).ring ⊔ J.map (X.snd Y).ring) = (X.fst Y).pt ⁻¹' X.zeros I ∩ (X.snd Y).pt ⁻¹' Y.zeros J := by
    rw [zeros_sup, Map.zeros_map, Map.zeros_map]
  refine ⟨?_, Mod.localWeakLefschetz_of_factor fun (g, h) p z => ?_⟩
  · obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro w.nonempty w'.nonempty
    obtain ⟨z, rfl, rfl⟩ := X.exists_pt_prod Y x y
    exact ⟨z, Z.ge ⟨hx, hy⟩⟩
  obtain ⟨⟨s, hs, H⟩, t, ht, H'⟩ := And.intro (w.out.exists_level g (Z.le z).1) (w'.out.exists_level h (Z.le z).2)
  refine ⟨(X.fst Y).form s * (X.snd Y).form t, p.isPrime.mul_notMem (mt (Map.mem_pt _ s.mem).2 hs) (mt (Map.mem_pt _ t.mem).2 ht), fun n => ?_⟩
  obtain ⟨⟨i, l, H⟩, j, l', H'⟩ := And.intro (H n) (H' n)
  obtain ⟨⟨μ, e⟩, ν, e'⟩ := And.intro (exists_isBox_modIdeal (I ^ i) (J ^ j)) (exists_isBox_modIdeal (I ^ n) (J ^ n))
  let S (i j : ℕ) := (I ^ i).map (X.fst Y).ring ⊔ (J ^ j).map (X.snd Y).ring
  let r {U V : Ideal (X.prod Y).A} (l : U ≤ V) := Submodule.factor (Submodule.smul_mono_left (N := (⊤ : Submodule (X.prod Y).A (X.prod Y).A)) l)
  have a : S i j ≤ S n n := sup_le_sup (Ideal.map_mono (Ideal.pow_le_pow_right l)) (Ideal.map_mono (Ideal.pow_le_pow_right l'))
  have b : S n n ≤ (I.map (X.fst Y).ring ⊔ J.map (X.snd Y).ring) ^ n := by
    simpa only [S, Ideal.map_pow] using sup_le (Ideal.pow_right_mono le_sup_left n) (Ideal.pow_right_mono le_sup_right n)
  refine ⟨i + j, (X.prod Y).O.modIdeal (S i j), Mod.toQuot _ _, r b ∘ₗ r a, by omega, ?_, fun _ => rfl, fun c => ?_⟩
  · exact (Submodule.smul_mono_left (by simpa only [S, Ideal.map_pow] using Ideal.sup_pow_add_le_pow_sup_pow)).trans (Submodule.ker_mkQ _).ge
  obtain ⟨c, rfl⟩ := (μ.sections.part g h).surjective c
  induction c with
  | add _ _ a b => simpa only [map_add, Submodule.coe_add, smul_add] using add_mem a b
  | tmul c d =>
    obtain ⟨⟨m, u⟩, m', v⟩ := And.intro (H c c.2) (H' d d.2)
    rw [IsBox.part_tmul, IsBox.sections_tmul, ← mapH_mapH, μ.cup_natural ν (Submodule.factorPow I _ l) (Submodule.factorPow J _ l') (r a)
      (by rintro ⟨x⟩ ⟨y⟩; exact (congrArg (r a) (e x y)).trans (e' x y).symm), ← map_smul, Form.val_mul, mul_smul, Map.form_val, Map.form_val,
      ← ν.cup_smul_right, ← ν.cup_smul_left, u, v, ν.cup_toH_toH, mapH_toH]
    exact ⟨_, rfl⟩

end RamanujanBound.Variety
