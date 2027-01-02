import pandas as pd
import torch
import gc
import zipfile
import sys
from transformers import AutoTokenizer, AutoModelForCausalLM, BitsAndBytesConfig
from peft import PeftModel

print("\n--- INITIATING NATIVE OMEGA ENGINE INFERENCE (OOM FIX APPLIED) ---")

# 1. THE JUPYTER VRAM NUKE:
# Jupyter secretly keeps objects alive in 'Out' arrays and traceback histories.
# We must obliterate them before PyTorch can reclaim the VRAM.
try:
    if 'get_ipython' in globals():
        ipython = get_ipython()
        ipython.magic("%reset -f out") 
        ipython.magic("%reset -f in")
except Exception as e:
    print("Not running in Jupyter, skipping magic reset.")

# Force delete everything we can think of
variables_to_nuke = ['trainer', 'model', 'base_model', 'peft_model', 'tokenized_dataset', 'outputs', 'inputs']
for var in variables_to_nuke:
    if var in globals():
        del globals()[var]
    if var in locals():
        del locals()[var]

# Run Garbage collection aggressively 3 times
for _ in range(3):
    gc.collect()

torch.cuda.empty_cache()

# Double check what VRAM was reclaimed
vram_allocated = torch.cuda.memory_allocated() / (1024 ** 3)
print(f"VRAM currently occupied after nuke: {vram_allocated:.2f} GB")
if vram_allocated > 5.0:
    print("WARNING: VRAM is still dangerously high. The Trainer may not have fully unloaded.")

# 2. Fast Pipeline: Reload "Mini" Transformer (No Mamba C++ compilation required)
base_model_id = "nvidia/Nemotron-Mini-4B-Instruct"
tokenizer = AutoTokenizer.from_pretrained(base_model_id)

if tokenizer.pad_token is None:
    tokenizer.pad_token = tokenizer.eos_token

# Re-enabling 4-Bit quantization. This works perfectly on the Mini Transformer
# without hitting the Mamba byte-cast exception.
bnb_config = BitsAndBytesConfig(
    load_in_4bit=True,
    bnb_4bit_use_double_quant=True,
    bnb_4bit_quant_type="nf4",
    bnb_4bit_compute_dtype=torch.float16
)

# Mount base model in 4-bit config to obliterate VRAM footprint
base_model = AutoModelForCausalLM.from_pretrained(
    base_model_id,
    device_map="auto",
    quantization_config=bnb_config,
    low_cpu_mem_usage=True
)

print("Mounting trained topological adapter...")
try:
    model = PeftModel.from_pretrained(base_model, "./omega_adapter")
    model.eval()
    print("LoRA Adapter mounted successfully.")
except Exception as e:
    print(f"Error loading adapter. Run your training cell first: {e}")

# ... proceed with inference ...
