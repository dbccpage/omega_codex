import Gln.GaussianModel.Ramanujan.Variety.Koszul.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section

namespace RamanujanBound.Variety.Mod
open Finset CategoryTheory Function TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} {σ : Type} {M N P : X.Mod} {s : σ → X.Form} {g : X.G} {p i : ℕ} {c b : Finset σ → M}

theorem Cochain.map (h : M.Cochain s p g c) (f : M ⟶ N) : N.Cochain s p g (f.hom ∘ c) :=
  ⟨fun T => f.map_mem (h.mem T), fun T n => by simp [h.zero T n]⟩

theorem Cochain.sub (h : M.Cochain s p g c) (h' : M.Cochain s p g b) : M.Cochain s p g (c - b) :=
  ⟨fun T => sub_mem (h.mem T) (h'.mem T), fun T n => by simp [h.zero T n, h'.zero T n]⟩

theorem Cochain.eq_zero (h : M.Cochain s p g c) (z : ∀ T, #T = p → c T = 0) : c = 0 := funext fun T => (em _).elim (z T) (h.zero T)

theorem Cochain.lift (h : M.Cochain s p g c) (f : N ⟶ M) (hf : ∀ T, #T = p → ∃ n, f n = c T) : ∃ b, N.Cochain s p g b ∧ f.hom ∘ b = c := by
  choose! b hb e using fun T hT => exists_preimage f (h.mem T) (hf T hT)
  refine ⟨fun T => if #T = p then b T else 0, ⟨fun T => ?_, fun T n => by simp [n]⟩, funext fun T => ?_⟩ <;> by_cases n : #T = p <;>
    simp [n, hb, e, h.zero]

variable [LinearOrder σ]

theorem Cochain.d (h : M.Cochain s p g c) : M.Cochain s (p + 1) g (Koszul.d (fun i => (s i).val) c) where
  mem T := sum_mem fun i hi => zsmul_mem (M.smul_mem' (s i).mem (h.mem _) (by rw [← add_sum_erase _ _ hi]; abel)) _
  zero T n := sum_eq_zero fun i hi => by simp [h.zero (T.erase i) (by have := card_erase_add_one hi; omega)]

theorem Cochain.exists_of_d (h : M.Cochain s (p + 1) g (Koszul.d (fun i => (s i).val) c)) :
    ∃ b, M.Cochain s p g b ∧ Koszul.d (fun i => (s i).val) b = Koszul.d (fun i => (s i).val) c := by
  let b T := if #T = p then M.proj (g + ∑ i ∈ T, (s i).deg) (c T) else 0
  have hb : M.Cochain s p g b := ⟨fun T => by simp only [b]; split_ifs <;> simp, fun T n => by simp [b, n]⟩
  refine ⟨b, hb, sub_eq_zero.1 ((hb.d.sub h).eq_zero fun T n => sub_eq_zero.2 ?_)⟩
  rw [← M.proj_of_mem (h.mem T), Koszul.d_apply, Koszul.d_apply, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_zsmul, M.proj_smul (s i).mem]
  simp [b, hi, n, add_sub_assoc]

theorem Cochain.d_eq_zero (h : M.Cochain s 0 g (Koszul.d (fun i => (s i).val) c)) : Koszul.d (fun i => (s i).val) c = 0 :=
  h.eq_zero (by simp [Koszul.d_apply])

namespace KoszulExact

theorem cases (h : M.KoszulExact s p g) (hc : M.Cochain s p g c) (z : Koszul.d (fun i => (s i).val) c = 0) :
    c = 0 ∨ ∃ q b, q + 1 = p ∧ M.Cochain s q g b ∧ Koszul.d (fun i => (s i).val) b = c := by
  obtain ⟨b, rfl⟩ := h c hc z
  cases p with
  | zero => exact .inl hc.d_eq_zero
  | succ q => exact .inr ⟨q, hc.exists_of_d.imp fun _ h => ⟨rfl, h⟩⟩

theorem of_eq_bot (h : ∀ T : Finset σ, #T = p → M.deg (g + ∑ i ∈ T, (s i).deg) = ⊥) : M.KoszulExact s p g := fun c hc _ =>
  ⟨0, by rw [map_zero, hc.eq_zero fun T n => (h T n).le (hc.mem T)]⟩

theorem of_hom (h : N.KoszulExact s p g) (f : M ⟶ N) (inj : ∀ T : Finset σ, #T = p → ∀ m ∈ M.deg (g + ∑ i ∈ T, (s i).deg), f m = 0 → m = 0)
    (surj : ∀ T : Finset σ, #T + 1 = p → ∀ n ∈ N.deg (g + ∑ i ∈ T, (s i).deg), ∃ m, f m = n) : M.KoszulExact s p g := fun c hc z => by
  obtain e | ⟨q, b, rfl, hb, e⟩ := h.cases (hc.map f) (by rw [Koszul.d_comp, z]; ext; simp)
  · exact ⟨0, by rw [map_zero, hc.eq_zero fun T n => inj T n _ (hc.mem T) (congrFun e T)]⟩
  obtain ⟨a, ha, rfl⟩ := hb.lift f fun T n => surj T (by rw [n]) _ (hb.mem T)
  rw [Koszul.d_comp] at e
  exact ⟨a, sub_eq_zero.1 ((ha.d.sub hc).eq_zero fun T n => inj T n _ ((ha.d.sub hc).mem T) (by simpa [sub_eq_zero] using congrFun e T))⟩

theorem map (h : M.KoszulExact s p g) (f : M ⟶ N) (inj : ∀ T : Finset σ, #T = p + 1 → ∀ m ∈ M.deg (g + ∑ i ∈ T, (s i).deg), f m = 0 → m = 0)
    (surj : ∀ T : Finset σ, #T = p → ∀ n ∈ N.deg (g + ∑ i ∈ T, (s i).deg), ∃ m, f m = n) : N.KoszulExact s p g := fun c hc z => by
  obtain ⟨a, ha, rfl⟩ := hc.lift f fun T n => surj T n _ (hc.mem T)
  rw [Koszul.d_comp] at z
  obtain ⟨b, rfl⟩ := h a ha (ha.d.eq_zero fun T n => inj T n _ (ha.d.mem T) (congrFun z T))
  exact ⟨_, Koszul.d_comp ..⟩

theorem eq_zero (h : M.KoszulExact s 0 g) {m : M} (hm : m ∈ M.deg g) (z : ∀ i, (s i).val • m = 0) : m = 0 := by
  obtain e | ⟨_, _, ⟨⟩, _⟩ := h.cases (c := fun T => if T = ∅ then m else 0) ⟨fun T => by split_ifs <;> simp [*], by simp +contextual⟩
    (funext fun T => sum_eq_zero fun i _ => by simp [z])
  simpa using congrFun e ∅

theorem exists_sum [Fintype σ] (h : M.KoszulExact s (Fintype.card σ) (g - ∑ i, (s i).deg)) {m : M} (hm : m ∈ M.deg g) :
    ∃ v : σ → M, (∀ j, v j ∈ M.deg (g - (s j).deg)) ∧ ∑ j, (s j).val • v j = m := by
  have hc : M.Cochain s (Fintype.card σ) (g - ∑ i, (s i).deg) fun T => if T = univ then m else 0 :=
    ⟨fun T => by split_ifs <;> simp [*], by simp +contextual [card_eq_iff_eq_univ]⟩
  obtain e | ⟨q, b, -, hb, e⟩ := h.cases hc (hc.d.eq_zero fun T n => by have := card_le_univ T; omega)
  · exact ⟨0, by simp, by simpa using (congrFun e univ).symm⟩
  refine ⟨fun j => Koszul.sign j univ • b (univ.erase j), fun j => zsmul_mem (by simpa using hb.mem (univ.erase j)) _, ?_⟩
  simpa [Koszul.d_apply, smul_comm (s _).val] using congrFun e univ

end KoszulExact

section
variable {f : M ⟶ N} {f' : N ⟶ P} (hf : Injective f.hom) (h : Function.Exact f.hom f'.hom) (hf' : Surjective f'.hom)
include hf h hf'

theorem koszul₁ (hN : N.KoszulExact s p g) (hP : ∀ q, q + 1 = p → P.KoszulExact s q g) : M.KoszulExact s p g := fun c hc z => by
  obtain e | ⟨q, b, hq, hb, e⟩ := hN.cases (hc.map f) (by rw [Koszul.d_comp, z]; ext; simp)
  · exact ⟨0, funext fun T => hf (by simpa using (congrFun e T).symm)⟩
  obtain ⟨a, ha⟩ := hP q hq _ (hb.map f') (by rw [Koszul.d_comp, e]; ext; simp [h.apply_apply_eq_zero])
  obtain ⟨a, rfl⟩ := hf'.comp_left a
  rw [Koszul.d_comp] at ha
  choose m hm using fun T => (h ((b - Koszul.d (fun i => (s i).val) a) T)).1 (by simpa [sub_eq_zero] using (congrFun ha T).symm)
  exact ⟨m, hf.comp_left (by simp only [← Koszul.d_comp, show f.hom ∘ m = _ from funext hm, map_sub, Koszul.d_d, sub_zero, e])⟩

theorem koszul₂ (hM : M.KoszulExact s p g) (hP : P.KoszulExact s p g) : N.KoszulExact s p g := by
  have key c (hc : N.Cochain s p g c) (z : Koszul.d (fun i => (s i).val) c = 0) (e : ∀ T, f' (c T) = 0) :
      ∃ b, Koszul.d (fun i => (s i).val) b = c := by
    obtain ⟨a, ha, rfl⟩ := hc.lift f fun T _ => (h _).1 (e T)
    rw [Koszul.d_comp] at z
    obtain ⟨b, rfl⟩ := hM a ha (funext fun T => hf (by simpa using congrFun z T))
    exact ⟨_, Koszul.d_comp ..⟩
  intro c hc z
  obtain e | ⟨q, b, rfl, hb, e⟩ := hP.cases (hc.map f') (by rw [Koszul.d_comp, z]; ext; simp)
  · exact key c hc z (congrFun e)
  obtain ⟨a, ha, rfl⟩ := hb.lift f' fun _ _ => hf' _
  rw [Koszul.d_comp] at e
  obtain ⟨b, hb⟩ := key _ (hc.sub ha.d) (by simp [z]) fun T => by simpa [sub_eq_zero] using (congrFun e T).symm
  exact ⟨b + a, by simp [hb]⟩

theorem koszul₃ (hM : M.KoszulExact s (p + 1) g) (hN : N.KoszulExact s p g) : P.KoszulExact s p g := fun c hc z => by
  obtain ⟨a, ha, rfl⟩ := hc.lift f' fun _ _ => hf' _
  rw [Koszul.d_comp] at z
  obtain ⟨m, hm, e⟩ := ha.d.lift f fun T _ => (h _).1 (congrFun z T)
  obtain ⟨b, rfl⟩ := hM m hm (hf.comp_left (by simp only [← Koszul.d_comp, e, Koszul.d_d]; ext; simp))
  obtain ⟨b, hb, e'⟩ := hm.exists_of_d
  obtain ⟨n, hn⟩ := hN _ (ha.sub (hb.map f)) (by rw [map_sub, Koszul.d_comp, e', e, sub_self])
  exact ⟨f'.hom ∘ n, by rw [Koszul.d_comp, hn]; ext; simp [h.apply_apply_eq_zero]⟩

end

theorem koszulExact_cech (M : X.Mod) (hs : X.irr ≤ (Ideal.span (.range fun i => (s i).val) ⊔ Module.annihilator X.A M).radical) (i p : ℕ)
    (g : X.G) : ((X.cech.K i).tensor M).KoszulExact s p g := fun c _ z => by
  obtain ⟨n, t, L, ⟨e⟩, h⟩ := X.cech.charts i
  have bij j : Bijective fun x : L j ⊗[X.A] M => (t j).val • x := by
    convert ((LinearEquiv.ofBijective (LinearMap.lsmul X.A (L j) (t j).val) (h j).2).rTensor M).bijective with x
    induction x with
    | tmul => rfl
    | add x y hx hy => rw [smul_add, map_add, hx, hy]
  have ann j : Module.annihilator X.A M ≤ Module.annihilator X.A (L j ⊗[X.A] M) := fun a ha => Module.mem_annihilator.2 fun x => by
    induction x with
    | tmul x m => rw [← tmul_smul, Module.mem_annihilator.1 ha, tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  choose b hb using fun j => Koszul.exists_d_eq (fun i => (s i).val) (Ideal.radical_mono (sup_le_sup_left (ann j) _) (hs (h j).1)) (bij j)
    (c := (e.hom ≫ piProj L j).hom.rTensor M ∘ c) (by rw [Koszul.d_comp, z]; ext; simp)
  refine ⟨∑ j, (piIncl L j ≫ e.inv).hom.rTensor M ∘ b j, funext fun T => ?_⟩
  simp only [map_sum, Koszul.d_comp, hb, Finset.sum_apply, Function.comp_apply]
  induction c T using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, sum_add_distrib, hx, hy]
  | tmul x m => simp [← sum_tmul, ← map_sum, univ_sum_single, inv_hom_apply e]

theorem koszulExact_H' (hs : X.irr ≤ (Ideal.span (.range fun i => (s i).val) ⊔ Module.annihilator X.A M).radical)
    (below : ∀ j q, j < i → j + q = i + p + 1 → (M.H j).KoszulExact s q g)
    (above : ∀ j q, i < j → j + q + 1 = i + p → (M.H j).KoszulExact s q g) : (M.H i).KoszulExact s p g := by
  let d i : (X.cech.K i).tensor M ⟶ (X.cech.K (i + 1)).tensor M := ⟨(X.cech.d i).hom.rTensor M, (tensorMap (X.cech.d i) (𝟙 M)).map_mem⟩
  let π i : ker (d i) ⟶ M.H i := ⟨X.cls i M, fun h => ⟨_, h, rfl⟩⟩
  have onto i : Surjective (π i).hom := Submodule.mkQ_surjective _
  have zero i (z : ker (d i)) : π i z = 0 ↔ z.1 ∈ X.coboundaries M i := Submodule.Quotient.mk_eq_zero _
  have dd i x : d (i + 1) (d i x) = 0 := by induction x using TensorProduct.inductionOn <;> simp_all [d, X.cech.d_d]
  let e i : (X.cech.K i).tensor M ⟶ ker (π (i + 1)) := 
    ⟨((d i).hom.codRestrict (d (i + 1)).hom.ker (dd i)).codRestrict (π (i + 1)).hom.ker fun x => (zero _ _).2 ⟨x, rfl⟩, (d i).map_mem⟩
  have onto' i : Surjective (e i).hom := fun z => ((zero _ _).1 z.2).imp fun _ h => Subtype.ext (Subtype.ext h)
  have ex i : Function.Exact (incl _ (π i).hom.ker).hom (π i).hom := LinearMap.exact_subtype_ker_map _
  have ex' i : Function.Exact (incl _ (d i).hom.ker).hom (e i).hom := fun x =>
    (Subtype.ext_iff.trans Subtype.ext_iff).trans (LinearMap.exact_subtype_ker_map (d i).hom x)
  refine koszul₃ Subtype.val_injective (ex i) (onto i) ?_ ?_
  · clear above
    induction i generalizing p with
    | zero => exact .of_eq_bot fun _ _ => (Submodule.eq_bot_iff _).2 fun z _ => Subtype.ext (Subtype.ext ((zero 0 _).1 z.2))
    | succ i ih =>
      exact koszul₃ Subtype.val_injective (ex' i) (onto' i) (koszul₂ Subtype.val_injective (ex i) (onto i)
        (ih fun j q _ _ => below j q (by omega) (by omega)) (below _ _ (by omega) (by omega))) (koszulExact_cech M hs _ _ _)
  · clear below
    induction p using Nat.strong_induction_on generalizing i with | _ p ih =>
    exact koszul₁ Subtype.val_injective (ex' i) (onto' i) (koszulExact_cech M hs _ _ _) fun q _ =>
      koszul₁ Subtype.val_injective (ex _) (onto _) (ih q (by omega) fun j r _ _ => above j r (by omega) (by omega))
        fun r _ => above _ _ (by omega) (by omega)

theorem koszulExact_H (hs : X.NoZero s) (below : ∀ j q, j < i → j + q = i + p + 1 → (M.H j).KoszulExact s q g)
    (above : ∀ j q, i < j → j + q + 1 = i + p → (M.H j).KoszulExact s q g) : (M.H i).KoszulExact s p g :=
  koszulExact_H' (le_trans hs (Ideal.radical_mono le_sup_left)) below above

end RamanujanBound.Variety.Mod
