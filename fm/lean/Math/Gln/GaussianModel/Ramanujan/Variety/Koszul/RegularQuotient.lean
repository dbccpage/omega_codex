import Gln.GaussianModel.Ramanujan.Variety.Koszul.Depth
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LocalCohomologyShift
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn

namespace RamanujanBound.Variety
open Finset CategoryTheory Function Filter Variety.Mod

variable {k : Type} [CommRing k] {X : Variety k} {M : X.Mod} {g h : X.G} {n D i : ℕ} {s : Fin n → X.Form}

theorem FlatOn.ker_koszulD {σ : Type} [Fintype σ] [LinearOrder σ] {s : σ → X.Form} {S : Set X.Point} (h : X.FlatOn S M)
    (hS : S ⊆ (X.zeros (.span (.range fun i => (s i).val)))ᶜ) (p : ℕ) : X.FlatOn S (M.koszulD s p).hom.ker := by
  obtain ⟨j, hj⟩ : ∃ j, Fintype.card σ < p + j := ⟨Fintype.card σ + 1, by omega⟩
  have flat p : X.FlatOn S (M.koszul s p) := .pi fun _ => h
  induction j generalizing p with
  | zero =>
    exact (flat p).of_equiv (LinearEquiv.ofTop _ (Submodule.eq_top_iff'.2 fun _ => funext fun T => absurd (card_le_univ T.1) (by omega))).symm
  | succ j ih =>
    exact (flat p).kernel (f := Submodule.subtype _) (g := (M.koszulD s p).hom.codRestrict _ koszulD_koszulD) (ih (p + 1) (by omega))
      (.of_injective Subtype.val_injective) (.of_exact fun x => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map _ x))
      ((exactOn_iff_surjOn koszulD_koszulD).1 (exactOn_koszulD.mono hS))

namespace RegularSeq
variable (reg : X.RegularSeq M (.ofFn fun i => (s i).val))
include reg

section
variable {P : ℕ → X.Mod → Prop} (zero : ∀ Q : X.Mod, Subsingleton Q → P 0 Q)
  (step : ∀ p ≤ n, ∀ (Q Q' : X.Mod) (f : Q ⟶ M.koszul s p) (f' : M.koszul s p ⟶ Q'),
    X.InjOn .univ f.hom → Function.Exact f.hom f'.hom → Surjective f'.hom → P p Q → P (p + 1) Q')
include zero step

theorem exists_syzygy (p : ℕ) (hp : p ≤ n) : ∃ (Q : X.Mod) (f : Q ⟶ M.koszul s p), P p Q ∧ X.InjOn .univ f.hom ∧
    ∀ c, (∃ b, Koszul.d (fun i => (s i).val) b = M.pad s p c) ↔ ∃ q, f q = c := by
  induction p with
  | zero =>
    refine ⟨_, incl _ ⊥, zero _ (inferInstanceAs (Subsingleton (⊥ : Submodule X.A _))), .of_injective Subtype.val_injective, fun c => ⟨fun ⟨b, e⟩ => ?_, ?_⟩⟩
    · exact ⟨⟨c, (one_smul X.A c).symm.trans (smul_eq_zero_of_d (e.trans (one_smul ..).symm))⟩, rfl⟩
    · rintro ⟨⟨_, rfl⟩, rfl⟩
      exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | succ p ih =>
    obtain ⟨Q, f, hQ, inj, im⟩ := ih (by omega)
    refine ⟨coker f, desc (M.koszulD s p) f.hom.range fun c hc => ?_, step p (by omega) _ _ f (toQuot _ _) inj f.hom.exact_map_mkQ_range
      (Submodule.mkQ_surjective _) hQ, X.injOn_iff.2 fun x _ => (Submodule.mkQ_surjective _).forall.2 fun c z => ?_, fun c => ⟨fun ⟨b, e⟩ => ?_, ?_⟩⟩
    · obtain ⟨b, e⟩ := (im c).2 hc
      exact koszulD_eq_zero.2 (by rw [← e, Koszul.d_d])
    · obtain ⟨a, ha, b, e⟩ := reg.exists_d_eq x (koszulD_eq_zero.1 z) (pad_of_ne c (by simp; omega))
      exact ⟨a, ha, (Submodule.Quotient.mk_eq_zero _).2 ((im (a • c)).1 ⟨b, e.trans (map_smul ..).symm⟩)⟩
    · obtain ⟨b, e⟩ := exists_koszulD (e.trans (one_smul X.A _).symm)
      exact ⟨Submodule.Quotient.mk b, e.trans (one_smul ..)⟩
    · rintro ⟨⟨b⟩, rfl⟩
      exact ⟨_, (pad_koszulD b).symm⟩

theorem koszul_induction : P (n + 1) ((M.modIdeal (.span (.range fun i => (s i).val))).twist (∑ i, (s i).deg)) := by
  obtain ⟨Q, f, hQ, inj, im⟩ := reg.exists_syzygy zero step (Fintype.card (Fin n)) (by simp)
  simpa only [Fintype.card_fin] using step _ (by simp) _ _ f (M.fromKoszul s) inj (fun c => (exact_fromKoszul c).trans (im c)) fromKoszul_surjective hQ

end

theorem koszulExact (h : ∀ T : Finset (Fin n), M.Good (g + ∑ j ∈ T, (s j).deg)) {p : ℕ} (hp : p ≠ n) : M.KoszulExact s p g := by
  obtain l | l := hp.gt_or_lt
  · exact .of_eq_bot fun T _ => absurd (card_finset_fin_le T) (by omega)
  have good p : (M.koszul s p).Good g := good_pi.2 fun T => good_twist.2 (h T)
  obtain ⟨Q, f, hQ, inj, im⟩ := reg.exists_syzygy (P := fun _ Q => Q.Good g) (fun Q _ => (good_of_null .of_subsingleton).2 (Subsingleton.elim ..))
    (fun p _ _ _ _ _ a b c hQ => (hQ.from.coker (good p) a b c).good) p l.le
  intro c hc z
  obtain ⟨c, mem, rfl⟩ := hc.exists_pad
  refine (im c).2 ((Submodule.Quotient.mk_eq_zero f.hom.range).1 ((hQ.from.coker (f' := toQuot _ f.hom.range) (good p) inj
    f.hom.exact_map_mkQ_range (Submodule.mkQ_surjective _)).good.eq_zero ⟨c, mem, rfl⟩ (mem_torsion_iff_forms.2 fun x => ?_)))
  obtain ⟨a, ha, b, e⟩ := reg.exists_d_eq x z (pad_of_ne c (by simpa using hp.symm))
  obtain ⟨d, hd⟩ := not_forall.1 (mt X.O.mem_of_proj_mem ha)
  have := (M.koszul s p).proj_mem_of_mem (S := f.hom.range) ((im (a • c)).1 ⟨b, e.trans (map_smul ..).symm⟩) (d + g)
  rw [proj_smul_right _ mem, add_sub_cancel_right] at this
  exact ⟨⟨d, _, X.O.proj_mem d a⟩, hd, (Submodule.Quotient.mk_eq_zero _).2 this⟩

theorem good_modIdeal {I : Ideal X.A} [X.Homog I] (hI : I = .span (.range fun i => (s i).val))
    (h : ∀ T : Finset (Fin n), M.Good (g - ∑ j ∈ T, (s j).deg)) : (M.modIdeal I).Good g := by
  subst hI
  refine sub_add_cancel g _ ▸ good_twist.1 (reg.koszul_induction (P := fun _ Q => Q.Good (g - ∑ j, (s j).deg))
    (fun Q _ => (good_of_null .of_subsingleton).2 (Subsingleton.elim ..)) fun p _ Q Q' f f' a b c hQ =>
    (hQ.from.coker (good_pi.2 fun T => good_twist.2 ?_) a b c).good)
  convert h T.1ᶜ using 1
  rw [← sum_add_sum_compl T.1]; abel

theorem H_modIdeal_eq_bot {I : Ideal X.A} [X.Homog I] (hI : I = .span (.range fun i => (s i).val))
    (h : ∀ T : Finset (Fin n), (M.H (i + #T)).deg (g - ∑ j ∈ T, (s j).deg) = ⊥) : ((M.modIdeal I).H i).deg g = ⊥ := by
  subst hI
  have twist (M : X.Mod) {e i a b} (h : a + e = b) : ((M.twist e).H i).deg a = ⊥ ↔ (M.H i).deg b = ⊥ := h ▸ (M.cohomologyDegreePart_twist e i a).congr_left
  refine (twist _ (sub_add_cancel g (∑ j, (s j).deg))).1
    (reg.koszul_induction (P := fun p Q => ∀ j, j + p = i + n + 1 → (Q.H j).deg (g - ∑ j, (s j).deg) = ⊥)
    (fun Q _ _ _ => (Submodule.eq_bot_iff _).2 fun c _ => Null.of_subsingleton.H_eq_zero c) (fun p _ Q Q' f f' a b c hQ j e => ?_) i rfl)
  refine (ShortExact.of_on a (.of_exact b) (.of_surjective c)).bot₃ (H_pi_eq_bot.2 fun T => ?_) (hQ _ (by omega))
  obtain rfl : j = i + #T.1ᶜ := by rw [card_compl, Fintype.card_fin]; omega
  exact (twist M (by rw [← sum_add_sum_compl T.1]; abel)).2 (h T.1ᶜ)

end RegularSeq

theorem Mod.eventually_deep_modIdeal (hh : X.Ample h) (D : ℕ) (e : Fin n → X.G) (g a : X.G) : ∀ᶠ r : ℕ in atTop,
    ∀ (M : X.Mod) (s : Fin n → X.Form) (I : Ideal X.A) [X.Homog I], (∀ j, (s j).deg = e j) → I = .span (.range fun j => (s j).val) →
      X.RegularSeq M (.ofFn fun j => (s j).val) → M.Deep (D + n) h g → (M.modIdeal I).Deep D h (a - r • h) := by
  filter_upwards [eventually_all.2 fun T : Finset (Fin n) => eventually_deep hh (D + n) g (a - ∑ j ∈ T, e j)] with r H M s I _ he hI reg d i hi m
  refine reg.H_modIdeal_eq_bot hI fun T => ?_
  convert H T M d (i + #T) (by have := card_finset_fin_le T; omega) m using 2
  simp only [he]; abel

end RamanujanBound.Variety
