import Gln.GaussianModel.Ramanujan.Variety.Koszul.ExactSequences
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness

noncomputable section

namespace RamanujanBound.Variety.Mod
open Finset CategoryTheory Function

variable {k : Type} [CommRing k] {X : Variety k} {σ : Type} [Fintype σ] (M : X.Mod) {N : X.Mod} (s : σ → X.Form) {g : X.G} {p : ℕ}

abbrev koszul (p : ℕ) : X.Mod := pi fun T : {T : Finset σ // #T = p} => M.twist (∑ i ∈ T.1, (s i).deg)

def pad (p : ℕ) : M.koszul s p →ₗ[X.A] Finset σ → M := .pi fun T => if h : #T = p then .proj ⟨T, h⟩ else 0

variable {M s}

@[simp] theorem pad_val (c : M.koszul s p) (T : {T : Finset σ // #T = p}) : M.pad s p c T = c T := by simp [pad, T.2]

theorem pad_injective : Injective (M.pad s p) := fun _ _ h => funext fun T => (pad_val _ T).symm.trans ((congrFun h T).trans (pad_val _ T))

theorem pad_of_ne (c : M.koszul s p) {T : Finset σ} (h : #T ≠ p) : M.pad s p c T = 0 := by simp [pad, h]

theorem pad_restrict {c : Finset σ → M} (h : ∀ T, #T ≠ p → c T = 0) : M.pad s p (fun T => c T) = c := funext fun T => by
  by_cases e : #T = p <;> simp [pad, e, h]

theorem mem_koszul {c : M.koszul s p} : c ∈ (M.koszul s p).deg g ↔ M.Cochain s p g (M.pad s p c) :=
  ⟨fun h => ⟨fun T => (em (#T = p)).elim (fun e => pad_val c ⟨T, e⟩ ▸ mem_pi.1 h ⟨T, e⟩) fun e => by simp [pad_of_ne c e], fun _ => pad_of_ne c⟩,
    fun h => mem_pi.2 fun T => pad_val c T ▸ h.mem T⟩

theorem Cochain.exists_pad {c : Finset σ → M} (h : M.Cochain s p g c) : ∃ b ∈ (M.koszul s p).deg g, M.pad s p b = c :=
  ⟨_, mem_pi.2 fun T => h.mem T, pad_restrict h.zero⟩

abbrev koszulMap (f : M ⟶ N) (s : σ → X.Form) (p : ℕ) : M.koszul s p ⟶ N.koszul s p := piMap fun _ => twistMap f _

variable (M s) in
@[simps] def toKoszul : M ⟶ M.koszul s 0 := ⟨.pi fun _ => .id, fun h => mem_pi.2 fun T => by simpa [card_eq_zero.1 T.2] using h⟩

theorem toKoszul_bijective : Bijective (M.toKoszul s).hom :=
  ⟨fun _ _ h => congrFun h ⟨∅, rfl⟩, fun c => ⟨c ⟨∅, rfl⟩, funext fun T => congrArg c (Subtype.ext (card_eq_zero.1 T.2).symm)⟩⟩

variable (M s) in
@[simps] def fromKoszul : M.koszul s (Fintype.card σ) ⟶ (M.modIdeal (.span (.range fun i => (s i).val))).twist (∑ i, (s i).deg) :=
  ⟨Submodule.mkQ _ ∘ₗ .proj ⟨univ, rfl⟩, fun h => ⟨_, mem_pi.1 h ⟨univ, rfl⟩, rfl⟩⟩

theorem fromKoszul_surjective : Surjective (M.fromKoszul s).hom := (Submodule.mkQ_surjective _).comp fun m => ⟨fun _ => m, rfl⟩

variable [LinearOrder σ]

variable (M s) in
def koszulD (p : ℕ) : M.koszul s p ⟶ M.koszul s (p + 1) :=
  ⟨LinearMap.funLeft _ _ Subtype.val ∘ₗ Koszul.d (fun i => (s i).val) ∘ₗ M.pad s p, fun h => mem_pi.2 fun T => (mem_koszul.1 h).d.mem T⟩

theorem koszulD_apply (c : M.koszul s p) (T) : M.koszulD s p c T = Koszul.d (fun i => (s i).val) (M.pad s p c) T := rfl

theorem pad_koszulD (c : M.koszul s p) : M.pad s (p + 1) (M.koszulD s p c) = Koszul.d (fun i => (s i).val) (M.pad s p c) :=
  pad_restrict (M := M) (p := p + 1) (c := Koszul.d (fun i => (s i).val) (M.pad s p c)) fun T n =>
    sum_eq_zero fun i hi => by simp [pad_of_ne c (T := T.erase i) (by have := card_erase_add_one hi; omega)]

theorem koszulD_restrict (c : Finset σ → M) (T) : M.koszulD s p (fun U => c U) T = Koszul.d (fun i => (s i).val) c T :=
  sum_congr rfl fun i hi => by simp [pad, hi, T.2]

@[simp] theorem koszulD_koszulD (c : M.koszul s p) : M.koszulD s (p + 1) (M.koszulD s p c) = 0 := by
  ext; rw [koszulD_apply, pad_koszulD, Koszul.d_d]; rfl

theorem koszulD_koszulMap (f : M ⟶ N) (c : M.koszul s p) : N.koszulD s p (koszulMap f s p c) = koszulMap f s (p + 1) (M.koszulD s p c) := by
  ext T
  have := koszulD_restrict (s := s) (f.hom ∘ M.pad s p c) T
  rw [Koszul.d_comp] at this
  exact (congrArg (N.koszulD s p · T) (funext fun U => congrArg f.hom (pad_val c U).symm)).trans this

theorem koszulD_eq_zero {c : M.koszul s p} : M.koszulD s p c = 0 ↔ Koszul.d (fun i => (s i).val) (M.pad s p c) = 0 :=
  ⟨fun h => by rw [← pad_koszulD, h, map_zero], fun h => funext fun T => congrFun h T⟩

theorem exists_koszulD {a : X.A} {c : M.koszul s (p + 1)} {b} (e : Koszul.d (fun i => (s i).val) b = a • M.pad s _ c) :
    ∃ b, M.koszulD s p b = a • c :=
  ⟨_, funext fun T => (koszulD_restrict b T).trans ((congrFun e T).trans (congrArg (a • ·) (pad_val c T)))⟩

theorem smul_eq_zero_of_d {a : X.A} {c : M.koszul s 0} {b} (e : Koszul.d (fun i => (s i).val) b = a • M.pad s _ c) : a • c = 0 :=
  funext fun T => ((congrFun e T).trans (congrArg (a • ·) (pad_val c T))).symm.trans (by rw [card_eq_zero.1 T.2]; rfl)

theorem exists_koszulD_eq_smul {a : X.A} (ha : a ∈ Ideal.span (.range fun i => (s i).val)) {c : M.koszul s (p + 1)} (h : M.koszulD s _ c = 0) :
    ∃ b, M.koszulD s p b = a • c :=
  have ⟨b, e⟩ := Koszul.exists_d_eq_smul _ ha (koszulD_eq_zero.1 h)
  exists_koszulD e

theorem smul_eq_zero_of_koszulD {a : X.A} (ha : a ∈ Ideal.span (.range fun i => (s i).val)) {c : M.koszul s 0} (h : M.koszulD s _ c = 0) :
    a • c = 0 :=
  have ⟨b, e⟩ := Koszul.exists_d_eq_smul _ ha (koszulD_eq_zero.1 h)
  smul_eq_zero_of_d e

theorem injOn_koszulD : X.InjOn (X.zeros (.span (.range fun i => (s i).val)))ᶜ (M.koszulD s 0).hom := X.injOn_iff.2 fun _ hx _ h =>
  have ⟨a, ha, n⟩ := Set.not_subset.1 hx
  ⟨a, n, smul_eq_zero_of_koszulD ha h⟩

theorem exactOn_koszulD : X.ExactOn (X.zeros (.span (.range fun i => (s i).val)))ᶜ (M.koszulD s p).hom (M.koszulD s (p + 1)).hom :=
  (X.exactOn_iff koszulD_koszulD).2 fun _ hx _ h =>
    have ⟨a, ha, n⟩ := Set.not_subset.1 hx
    ⟨a, n, exists_koszulD_eq_smul ha h⟩

variable (M s) in
abbrev toCycles : M ⟶ ker (M.koszulD s 1) := M.toKoszul s ≫ lift (M.koszulD s 0) _ koszulD_koszulD

theorem isoOn_toCycles : X.IsoOn (X.zeros (.span (.range fun i => (s i).val)))ᶜ (M.toCycles s).hom :=
  IsoOn.comp (f := (M.toKoszul s).hom) (.mk (.of_comp (g := Submodule.subtype _) injOn_koszulD) ((exactOn_iff_surjOn koszulD_koszulD).1 exactOn_koszulD))
    (.of_bijective toKoszul_bijective)

omit [Fintype σ] [LinearOrder σ] in
theorem _root_.RamanujanBound.Variety.NoZero.subset (hs : X.NoZero s) : .univ ⊆ (X.zeros (.span (.range fun i => (s i).val)))ᶜ :=
  fun x _ h => x.relevant (le_trans hs (x.isPrime.radical_le_iff.2 h))

theorem exact_fromKoszul (c : M.koszul s (Fintype.card σ)) :
    M.fromKoszul s c = 0 ↔ ∃ b, Koszul.d (fun i => (s i).val) b = M.pad s _ c := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h => ?_, fun ⟨b, e⟩ => ?_⟩
  · have : M.pad s _ c = Pi.single univ (c ⟨univ, rfl⟩) := funext fun T => by obtain rfl | n := eq_or_ne T univ <;> simp [pad, card_eq_iff_eq_univ, *]
    rw [this]
    refine (Submodule.smul_le (P := (Koszul.d fun i => (s i).val).range.comap (.single X.A (fun _ => M) univ))).2 (fun a ha m _ => ?_) h
    rw [Submodule.mem_comap, map_smul]
    exact Koszul.exists_d_eq_smul _ ha (funext fun T => sum_eq_zero fun i _ => by
      simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)])
  · simpa [e, pad] using Koszul.d_mem (fun i => (s i).val) b univ

theorem _root_.RamanujanBound.Variety.RegularSeq.exists_d_eq {n : ℕ} {s : Fin n → X.Form} (h : X.RegularSeq M (.ofFn fun i => (s i).val)) (x : X.Point)
    {c : Finset (Fin n) → M} (z : Koszul.d (fun i => (s i).val) c = 0) (top : c univ = 0) :
    ∃ a ∉ x.ideal, ∃ b, Koszul.d (fun i => (s i).val) b = a • c := by
  by_cases! hx : ¬ Ideal.span (.range fun i => (s i).val) ≤ x.ideal
  · exact (Set.not_subset.1 hx).imp fun a ha => ⟨ha.2, Koszul.exists_d_eq_smul _ ha.1 z⟩
  let f := LocalizedModule.mkLinearMap x.ideal.primeCompl M
  obtain ⟨b, e⟩ := Koszul.exists_d_eq_of_regular (fun i => (s i).val) (c := f ∘ c) (fun a m => by
    have r := (h x (by simpa [Ideal.ofList, Set.range] using hx)).regular_mod_prev a (by simp)
    have : Ideal.ofList ((List.ofFn fun i => (s i).val).take a) = .span ((fun i => (s i).val) '' .Iio a) := by
      refine congrArg Ideal.span (Set.ext fun b => ?_)
      simp only [List.mem_take_iff_getElem, List.getElem_ofFn, List.length_ofFn]
      exact ⟨fun ⟨j, l, e⟩ => ⟨_, Fin.lt_def.2 (lt_min_iff.1 l).1, e⟩, fun ⟨j, l, e⟩ => ⟨j, lt_min l j.2, e⟩⟩
    rw [this, List.getElem_ofFn, isSMulRegular_quotient_iff_mem_of_smul_mem] at r
    exact r m) (by rw [Koszul.d_comp, z]; ext; simp) (by simp [top])
  let F := LinearMap.pi fun T : Finset (Fin n) => f ∘ₗ LinearMap.proj T
  obtain ⟨⟨b', u⟩, hu⟩ := IsLocalizedModule.surj x.ideal.primeCompl F b
  obtain ⟨v, hv⟩ := IsLocalizedModule.exists_of_eq (S := x.ideal.primeCompl) (f := F) (x₁ := Koszul.d (fun i => (s i).val) b') (x₂ := u.1 • c) <| by
    rw [map_smul]
    exact (Koszul.d_comp _ f b').symm.trans ((congrArg _ hu.symm).trans ((map_smul _ u.1 b).trans (congrArg _ e)))
  exact ⟨_, (v * u).2, v.1 • b', by rw [map_smul]; exact hv.trans (mul_smul v.1 u.1 c).symm⟩

theorem _root_.RamanujanBound.Variety.RegularSeq.exactOn_koszulD {n : ℕ} {s : Fin n → X.Form} (h : X.RegularSeq M (.ofFn fun i => (s i).val))
    (hp : p + 1 ≠ n) : X.ExactOn .univ (M.koszulD s p).hom (M.koszulD s (p + 1)).hom :=
  (X.exactOn_iff koszulD_koszulD).2 fun x _ c z =>
    have ⟨a, ha, b, e⟩ := h.exists_d_eq x (koszulD_eq_zero.1 z) (pad_of_ne c (by simpa using hp.symm))
    ⟨a, ha, exists_koszulD e⟩

theorem _root_.RamanujanBound.Variety.RegularSeq.injOn_koszulD {n : ℕ} {s : Fin n → X.Form} (h : X.RegularSeq M (.ofFn fun i => (s i).val)) (hn : n ≠ 0) :
    X.InjOn .univ (M.koszulD s 0).hom := X.injOn_iff.2 fun x _ c z =>
  have ⟨a, ha, b, e⟩ := h.exists_d_eq x (koszulD_eq_zero.1 z) (pad_of_ne c (by simpa))
  ⟨a, ha, smul_eq_zero_of_d e⟩

end RamanujanBound.Variety.Mod
