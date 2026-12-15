"""Resolve a frozen OpenCL device identity; driver enumeration order is unstable."""
import ctypes as c
import ctypes.util
import os


def inventory():
    cl=c.WinDLL("OpenCL.dll") if os.name == "nt" else c.CDLL(c.util.find_library("OpenCL"))
    cl.clGetPlatformIDs.argtypes=[c.c_uint,c.POINTER(c.c_void_p),c.POINTER(c.c_uint)]
    cl.clGetDeviceIDs.argtypes=[c.c_void_p,c.c_ulonglong,c.c_uint,c.POINTER(c.c_void_p),c.POINTER(c.c_uint)]
    cl.clGetPlatformInfo.argtypes=[c.c_void_p,c.c_uint,c.c_size_t,c.c_void_p,c.POINTER(c.c_size_t)]
    cl.clGetDeviceInfo.argtypes=[c.c_void_p,c.c_uint,c.c_size_t,c.c_void_p,c.POINTER(c.c_size_t)]
    n=c.c_uint()
    if cl.clGetPlatformIDs(0,None,c.byref(n)):
        raise ValueError("OPENCL_ENUMERATION_FAILED")
    ps=(c.c_void_p*n.value)()
    if cl.clGetPlatformIDs(n,ps,None):
        raise ValueError("OPENCL_ENUMERATION_FAILED")
    rows=[]
    for i,p in enumerate(ps):
        name=c.create_string_buffer(4096)
        if cl.clGetPlatformInfo(p,0x0902,len(name),name,None):
            raise ValueError("OPENCL_PLATFORM_NAME_FAILED")
        count=c.c_uint()
        status=cl.clGetDeviceIDs(p,0xFFFFFFFF,0,None,c.byref(count))
        if status == -1:
            continue
        if status:
            raise ValueError("OPENCL_DEVICES_FAILED")
        devices=(c.c_void_p*count.value)()
        if cl.clGetDeviceIDs(p,0xFFFFFFFF,count,devices,None):
            raise ValueError("OPENCL_DEVICES_FAILED")
        for j,device in enumerate(devices):
            label=c.create_string_buffer(4096)
            if cl.clGetDeviceInfo(device,0x102B,len(label),label,None):
                raise ValueError("OPENCL_DEVICE_NAME_FAILED")
            rows.append({"platform_index":i,"platform_name":name.value.decode(),"device_index":j,"device_name":label.value.decode()})
    return rows


def resolve(properties):
    matches=[row for row in inventory() if row["platform_name"] == properties["OpenCLPlatformName"] and row["device_name"] == properties["DeviceName"]]
    if len(matches) != 1:
        raise ValueError("PINNED_OPENCL_DEVICE_UNAVAILABLE_OR_AMBIGUOUS")
    row=matches[0]
    return {"OpenCLPlatformIndex":str(row["platform_index"]),"DeviceIndex":str(row["device_index"]),"Precision":properties["Precision"]}
